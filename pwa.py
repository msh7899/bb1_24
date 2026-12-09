#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
pwa.py  —  "Install the app" (PWA) + call-notification onboarding for eleXify Byte Box
======================================================================================

Install (one block at the very end of the app file, right after the videocall block)
------------------------------------------------------------------------------------
    try:
        import pwa
        pwa.init_pwa(app, globals())
    except Exception as _pwa_err:
        print("[PWA] disabled:", _pwa_err)

What it does
------------
* Serves /manifest.webmanifest and the app icons (generated in pure Python, no Pillow needed;
  drop your own icon-192.png / icon-512.png / icon-maskable-512.png / apple-touch-icon.png into
  ~/.eleXify/pwa/ to override).
* Injects the manifest tags + /pwa/pwa.js into the login page AND the main page. The script:
    - shows an "Install the Byte Box app" banner (Chrome / Edge / Android: native prompt;
      iPhone / iPad: "Add to Home Screen" steps),
    - walks the user through the one-time certificate trust when the page is not yet a trusted
      secure context (the device uses its own local CA, see videocall.py),
    - inside the installed app asks for notification permission and sends a test notification.
* Call alerts while the app is OPEN come from videocall.py (long-poll + Service Worker) and work on an
  offline hotspot, exactly as before.
* Call alerts while the app is CLOSED use Web Push (needs `pip3 install pywebpush`): the device sends the
  alert through the browser vendor's push service, so it only works while the device itself has internet
  (e.g. connected to a modem). On an offline hotspot the app has to be open - nothing else is possible.

Small, guarded runtime patches of videocall.py (each skipped + logged if its text changed):
  1. SW_JS gets a navigation-only fetch handler (Chrome's automatic install prompt ignores
     service workers without one). Only GET navigations to "/" are touched, never the
     long-poll, uploads or downloads.
  2. WIDGET_JS: call notifications get the app icon.

Public (no login) paths, because browsers fetch them without credentials / before login:
  /manifest.webmanifest, /pwa/*, /call/sw.js
"""
import os
import sys
import zlib
import json
import struct
import hashlib
import threading
import subprocess
import socket
import time
import base64
from urllib.parse import urlparse

from flask import request, jsonify, Response

PWA_VERSION = "3"
_G = {}
_icon_cache = {}
_icon_lock = threading.Lock()
SW_URL = "/call/sw.js"

# (file name, pixel size, glyph radius as a fraction of the size)
ICONS = {
    "icon-192.png": (192, 0.34),
    "icon-512.png": (512, 0.34),
    "icon-maskable-512.png": (512, 0.28),       # glyph kept inside the 40 % "safe zone"
    "apple-touch-icon.png": (180, 0.34),
}


# ----------------------------------------------------------------------------
# Icon renderer (pure Python, scanline anti-aliasing; an isometric "box")
# ----------------------------------------------------------------------------
def _png(size, rows):
    def chunk(t, d):
        c = struct.pack(">I", len(d)) + t + d
        return c + struct.pack(">I", zlib.crc32(t + d) & 0xffffffff)
    raw = bytearray()
    for r in rows:
        raw.append(0)
        raw += r
    return (b"\x89PNG\r\n\x1a\n" + chunk(b"IHDR", struct.pack(">IIBBBBB", size, size, 8, 2, 0, 0, 0))
            + chunk(b"IDAT", zlib.compress(bytes(raw), 9)) + chunk(b"IEND", b""))


def _render_icon(size, rad):
    SS = 4
    c0, c1 = (59, 130, 246), (30, 64, 175)             # same blue as the app logo
    cx = cy = size / 2.0
    R = rad * size
    k = 0.8660254 * R
    top, ur, lr, bot = (cx, cy - R), (cx + k, cy - R / 2), (cx + k, cy + R / 2), (cx, cy + R)
    ll, ul, ce = (cx - k, cy + R / 2), (cx - k, cy - R / 2), (cx, cy)
    faces = []
    for pts, alpha in (([top, ur, ce, ul], 1.0), ([ul, ce, bot, ll], 0.80), ([ce, ur, lr, bot], 0.58)):
        mx = sum(p[0] for p in pts) / 4.0
        my = sum(p[1] for p in pts) / 4.0
        faces.append(([(mx + (x - mx) * 0.93, my + (y - my) * 0.93) for x, y in pts], alpha,
                      min(p[1] for p in pts), max(p[1] for p in pts)))
    den = 2.0 * (size - 1)
    out = []
    for y in range(size):
        ch = [[int(c0[i] + (c1[i] - c0[i]) * (x + y) / den) for x in range(size)] for i in range(3)]
        for pts, alpha, ymin, ymax in faces:
            if y + 1 <= ymin or y >= ymax:
                continue
            cov = [0.0] * (size + 2)
            diff = [0.0] * (size + 2)
            lo, hi = size, -1
            n = len(pts)
            for s in range(SS):
                yy = y + (s + 0.5) / SS
                xs = []
                for i in range(n):
                    x1, y1 = pts[i]
                    x2, y2 = pts[(i + 1) % n]
                    if (y1 <= yy < y2) or (y2 <= yy < y1):
                        xs.append(x1 + (yy - y1) * (x2 - x1) / (y2 - y1))
                if len(xs) < 2:
                    continue
                xl, xr = min(xs), max(xs)
                il, ir = int(xl), int(xr)
                lo, hi = min(lo, il), max(hi, ir)
                if il == ir:
                    cov[il] += xr - xl
                else:
                    cov[il] += il + 1 - xl
                    cov[ir] += xr - ir
                    diff[il + 1] += 1.0
                    diff[ir] -= 1.0
            run = 0.0
            for x in range(max(lo, 0), min(hi, size - 1) + 1):
                run += diff[x]
                a = (cov[x] + run) * alpha / SS
                if a > 0:
                    a = min(a, 1.0)
                    for i in range(3):
                        v = ch[i][x]
                        ch[i][x] = int(v + (255 - v) * a)
        row = bytearray(size * 3)
        row[0::3], row[1::3], row[2::3] = bytes(ch[0]), bytes(ch[1]), bytes(ch[2])
        out.append(row)
    return _png(size, out)


def _pwa_dir():
    d = os.path.join(_G["SETTINGS_DIR"], "pwa")
    os.makedirs(d, exist_ok=True)
    return d


def _icon_bytes(name):
    with _icon_lock:
        if name in _icon_cache:
            return _icon_cache[name]
        d = _pwa_dir()
        for p in (os.path.join(d, name), os.path.join(d, "gen-v%s-%s" % (PWA_VERSION, name))):
            try:
                with open(p, "rb") as f:
                    data = f.read()
                if data[:8] == b"\x89PNG\r\n\x1a\n":
                    _icon_cache[name] = data
                    return data
            except OSError:
                pass
        size, rad = ICONS[name]
        data = _render_icon(size, rad)
        try:
            with open(os.path.join(d, "gen-v%s-%s" % (PWA_VERSION, name)), "wb") as f:
                f.write(data)
        except OSError:
            pass
        _icon_cache[name] = data
        return data


def _warm_icons():
    # Pi Zero class hardware needs a few seconds per icon once; do it in the background at boot.
    for name in ICONS:
        try:
            _icon_bytes(name)
        except Exception as e:
            print("[PWA] icon %s failed: %s" % (name, e))



_ip_cache = {"t": 0.0, "v": []}


def _local_ips():
    """IPv4 addresses of this device (hotspot + modem/ethernet), cached for a few seconds."""
    if time.time() - _ip_cache["t"] < 5:
        return _ip_cache["v"]
    ips = []
    try:
        out = subprocess.run(["hostname", "-I"], capture_output=True, text=True, timeout=2).stdout
        for tok in out.split():
            parts = tok.split(".")
            if len(parts) == 4 and all(p.isdigit() and int(p) < 256 for p in parts) and not tok.startswith(("127.", "169.254.")):
                ips.append(tok)
    except Exception:
        pass
    _ip_cache.update(t=time.time(), v=ips)
    return ips


def _mdns_name():
    try:
        h = socket.gethostname().split(".")[0].lower()
        return h + ".local" if h == "elexify" else ""      # the local CA only covers elexify.local
    except Exception:
        return ""


# ----------------------------------------------------------------------------
# Manifest
# ----------------------------------------------------------------------------
def _manifest():
    return {
        "id": "/",
        "name": "eleXify Byte Box",
        "short_name": "Byte Box",
        "description": "Files, tasks and video calls on your Byte Box",
        "start_url": "/",
        "scope": "/",
        "display": "standalone",
        "orientation": "any",
        "background_color": "#0f172a",
        "theme_color": "#1e40af",
        "lang": "en",
        "dir": "auto",
        "categories": ["productivity", "utilities"],
        "icons": [
            {"src": "/pwa/icon-192.png", "sizes": "192x192", "type": "image/png", "purpose": "any"},
            {"src": "/pwa/icon-512.png", "sizes": "512x512", "type": "image/png", "purpose": "any"},
            {"src": "/pwa/icon-maskable-512.png", "sizes": "512x512", "type": "image/png", "purpose": "maskable"},
        ],
        "shortcuts": [{
            "name": "Video call", "short_name": "Call", "url": "/?call=1",
            "icons": [{"src": "/pwa/icon-192.png", "sizes": "192x192", "type": "image/png"}],
        }],
        "launch_handler": {"client_mode": ["focus-existing", "auto"]},
    }



# ----------------------------------------------------------------------------
# Web Push (alerts while the app is closed; only when the device has internet)
# ----------------------------------------------------------------------------
PUSH_HOSTS = ("googleapis.com", "push.services.mozilla.com", "push.apple.com", "windows.com")   # SSRF allow-list
MAX_SUBS = 300
_push = {"ok": None, "path": "", "pub": "", "contact": "mailto:admin@example.com"}
_subs_lock = threading.Lock()
_kick = threading.Event()
_notified = {}          # room id -> {"t": created, "done": set(endpoints pushed OK), "tries": {endpoint: n}}
_log_t = {}
_last = []              # last push results (for /pwa/push/status)
_pool = {"ex": None}
MAX_TRIES = 4           # per device per call (a failed send is retried by the worker every few seconds)


def _plog(key, msg, every=300):
    if time.time() - _log_t.get(key, 0) > every:
        _log_t[key] = time.time()
        print("[PWA] push:", msg)


# ----------------------------------------------------------------------------
# System clock (the Pi has no RTC battery: after a power-off the time is behind, which breaks TLS to the push
# service and makes the VAPID token look expired). When the device is online the clock is checked against the
# "Date" header of several big HTTPS sites (works even when the local clock is wrong, no NTP/UDP needed) and fixed.
# Needs root, or passwordless sudo for `date` (the app already uses sudo for nmcli).
# ----------------------------------------------------------------------------
CLOCK_HOSTS = ("www.google.com", "www.cloudflare.com", "www.apple.com", "www.microsoft.com")
CLOCK_MAX_SKEW = 5          # seconds: smaller differences are left alone
_clock = {"msg": "not checked yet", "offset": None, "set_count": 0, "last_ok": None, "last_try": 0.0, "last_ok_m": 0.0}
_clock_lock = threading.Lock()


def _http_time(host):
    """Seconds the real time is AHEAD of this device's clock (negative = device is ahead), or None."""
    import ssl
    import http.client
    import email.utils
    ctx = ssl.create_default_context()
    ctx.check_hostname = False
    ctx.verify_mode = ssl.CERT_NONE         # certificates cannot be checked with a wrong clock; two hosts must agree instead
    t0 = time.time()
    c = http.client.HTTPSConnection(host, timeout=4, context=ctx)
    try:
        c.request("HEAD", "/", headers={"User-Agent": "Mozilla/5.0", "Connection": "close"})
        d = c.getresponse().getheader("Date")
        t1 = time.time()
    finally:
        try:
            c.close()
        except Exception:
            pass
    if not d:
        return None
    return email.utils.parsedate_to_datetime(d).timestamp() + 0.5 - (t0 + t1) / 2.0


def _set_system_time(epoch):
    cmd = ["date", "-u", "-s", "@%d" % int(epoch)]
    if getattr(os, "geteuid", lambda: 0)() != 0:
        cmd = ["sudo", "-n"] + cmd
    r = subprocess.run(cmd, capture_output=True, text=True, timeout=10)
    if r.returncode != 0:
        return False, (r.stderr or r.stdout or "date failed").strip()[:160]
    return True, ""


def _sync_clock(force=False):
    """Check the clock against the internet and fix it when it is off. True when the internet time was read."""
    if not _clock_lock.acquire(blocking=False):
        return False
    try:
        if not force and time.monotonic() - _clock["last_try"] < 60:
            return False
        _clock["last_try"] = time.monotonic()
        got = []
        agree = None
        for h in CLOCK_HOSTS:
            try:
                o = _http_time(h)
            except Exception:
                o = None
            if o is None:
                continue
            for x in got:
                if abs(x - o) <= 3:
                    agree = (x + o) / 2.0
                    break
            got.append(o)
            if agree is not None:
                break
        if agree is None:
            _clock["msg"] = ("no internet - clock not checked" if not got else "time sources disagree - clock left unchanged")
            return False
        _clock["offset"] = round(agree, 1)
        _clock["last_ok_m"] = time.monotonic()
        if abs(agree) <= CLOCK_MAX_SKEW:
            _clock["msg"] = "clock OK (off by %.1f s)" % agree
        else:
            ok, err = _set_system_time(time.time() + agree)
            if ok:
                _clock["set_count"] += 1
                _clock["msg"] = "clock was off by %d s and has been corrected" % int(agree)
                print("[PWA] clock: was off by %d s -> corrected from internet time" % int(agree))
            else:
                _clock["msg"] = "clock is off by %d s but could not be set: %s" % (int(agree), err)
                print("[PWA] clock: off by %d s but cannot set it (%s). Run the app as root or allow: <user> ALL=(ALL) NOPASSWD: /usr/bin/date" % (int(agree), err))
        _clock["last_ok"] = time.strftime("%Y-%m-%d %H:%M:%S")
        return True
    finally:
        _clock_lock.release()


def _ensure_clock():
    """Before sending a push: make sure the clock was verified recently (cheap when it was)."""
    if time.monotonic() - _clock["last_ok_m"] > 1800:
        _sync_clock()


def _clock_worker():
    time.sleep(8)
    while True:
        ok = _sync_clock(force=True)
        time.sleep(1800 if ok else 30)         # keep trying every 30 s until the device is online, then every 30 min


def _push_init():
    """VAPID keys + pywebpush availability. Returns True when push can be offered."""
    if _push["ok"] is not None:
        return _push["ok"]
    try:
        import pywebpush  # noqa: F401
        from cryptography.hazmat.primitives.asymmetric import ec
        from cryptography.hazmat.primitives import serialization as ser
        d = _pwa_dir()
        p = os.path.join(d, "vapid_private.pem")
        if os.path.exists(p):
            with open(p, "rb") as f:
                key = ser.load_pem_private_key(f.read(), None)
        else:
            key = ec.generate_private_key(ec.SECP256R1())
            pem = key.private_bytes(ser.Encoding.PEM, ser.PrivateFormat.PKCS8, ser.NoEncryption())
            fd = os.open(p, os.O_WRONLY | os.O_CREAT | os.O_TRUNC, 0o600)
            with os.fdopen(fd, "wb") as f:
                f.write(pem)
        pub = key.public_key().public_bytes(ser.Encoding.X962, ser.PublicFormat.UncompressedPoint)
        _push["path"] = p
        _push["pub"] = base64.urlsafe_b64encode(pub).rstrip(b"=").decode()
        try:
            with open(os.path.join(d, "push.json"), encoding="utf-8") as f:
                c = (json.load(f).get("contact") or "").strip()
            if c.startswith(("mailto:", "https://")):
                _push["contact"] = c
        except Exception:
            pass
        _push["ok"] = True
    except ImportError:
        print("[PWA] push disabled: run  pip3 install pywebpush  to get call alerts while the app is closed")
        _push["ok"] = False
    except Exception as e:
        print("[PWA] push disabled:", e)
        _push["ok"] = False
    return _push["ok"]


def _subs_path():
    return os.path.join(_pwa_dir(), "push_subs.json")


def _load_subs():
    try:
        with open(_subs_path(), encoding="utf-8") as f:
            d = json.load(f)
        return d if isinstance(d, dict) else {}
    except Exception:
        return {}


def _save_subs(d):
    p = _subs_path()
    tmp = p + ".tmp"
    with open(tmp, "w", encoding="utf-8") as f:
        json.dump(d, f)
    os.replace(tmp, p)


def _endpoint_ok(ep):
    try:
        u = urlparse(ep)
        h = u.hostname or ""
        return len(ep) < 1024 and u.scheme == "https" and any(h == x or h.endswith("." + x) for x in PUSH_HOSTS)
    except Exception:
        return False


def _b64ok(v, n):
    return isinstance(v, str) and 8 <= len(v) <= n and all(c.isalnum() or c in "-_=" for c in v)


def _body_text(lang, host):
    if lang == "fa":
        return "%s شما را به یک جلسه دعوت کرده است" % host
    return "%s is inviting you to a meeting" % host


def _record(rec, ok, info):
    _last.append({"t": int(time.time()), "ok": bool(ok), "info": str(info)[:160],
                  "host": urlparse(rec.get("endpoint", "")).hostname or "", "uid": rec.get("uid")})
    del _last[:-20]


def _send_one(rec, payload):
    from pywebpush import webpush, WebPushException
    try:
        webpush(subscription_info={"endpoint": rec["endpoint"], "keys": rec["keys"]}, data=json.dumps(payload),
                vapid_private_key=_push["path"], vapid_claims={"sub": _push["contact"]},
                ttl=int(rec.get("ttl") or 600), headers={"Urgency": "high"}, timeout=10)
        _record(rec, True, "sent")
        return True
    except WebPushException as e:
        code = getattr(getattr(e, "response", None), "status_code", None)
        body = ""
        try:
            body = (e.response.text or "")[:100]
        except Exception:
            pass
        _record(rec, False, "HTTP %s %s" % (code, body))
        if code in (404, 410):                              # subscription is gone for good
            with _subs_lock:
                d = _load_subs()
                if d.pop(rec["endpoint"], None) is not None:
                    _save_subs(d)
        _plog("send-%s" % code, "send failed (HTTP %s) %s %s" % (code, body, str(e)[:100]), every=30)
        if code in (400, 401, 403):                         # a wrong clock makes the VAPID token look expired
            _sync_clock()
    except Exception as e:                                  # no internet, DNS, TLS (wrong clock!), timeout ...
        _record(rec, False, "network: %s" % e)
        _plog("net", "NOT SENT - the device cannot reach the push service (internet / DNS / date-time?): %s" % str(e)[:160], every=30)
        _sync_clock()                                       # TLS fails when the clock is behind
    return False


def _send_many(jobs):
    """Send in parallel so one slow push service never delays the others. jobs = [(rec, payload)] -> [bool]"""
    if len(jobs) <= 1:
        return [_send_one(r, p) for r, p in jobs]
    if _pool["ex"] is None:
        from concurrent.futures import ThreadPoolExecutor
        _pool["ex"] = ThreadPoolExecutor(max_workers=6)
    futs = [_pool["ex"].submit(_send_one, r, p) for r, p in jobs]
    out = []
    for f in futs:
        try:
            out.append(bool(f.result(timeout=30)))
        except Exception:
            out.append(False)
    return out


def _scan_rooms():
    vc = sys.modules.get("videocall")
    if vc is None or not _push_init():
        return
    jobs = []
    now = time.monotonic()               # monotonic: the wall clock may be corrected at any moment
    with vc._cv:
        live = {rid: r for rid, r in vc._rooms.items() if not r.ended}
        for rid in [k for k in _notified if k not in live]:
            _notified.pop(rid, None)
        if not live:
            return
        with _subs_lock:
            subs = list(_load_subs().values())
        try:
            auth = _G["get_client_auth"]() or {}
        except Exception as e:
            auth = None
            _plog("auth", "could not read client list (%s) - only admin devices are alerted" % e, every=60)
        for rid, r in live.items():
            st = _notified.setdefault(rid, {"t": now, "done": set(), "tries": {}})
            if now - st["t"] > 600:                          # a call older than 10 minutes is not "ringing" any more
                continue
            for rec in subs:
                ep = rec.get("endpoint")
                if ep in st["done"] or st["tries"].get(ep, 0) >= MAX_TRIES:
                    continue
                if rec.get("uid") == r.host_uid:
                    continue
                if rec.get("role") != "admin" and (auth is None or str(rec.get("cid")) not in auth):
                    continue                                # member was deleted
                ident = {"uid": rec.get("uid"), "role": rec.get("role"), "cid": rec.get("cid")}
                if vc._visible(r, ident):
                    st["tries"][ep] = st["tries"].get(ep, 0) + 1
                    jobs.append((rid, rec, {"type": "call", "room": rid, "title": r.title,
                                            "body": _body_text(rec.get("lang"), r.host_name), "url": "/?call=1"}))
    if not jobs:
        return
    _ensure_clock()
    res = _send_many([(rec, payload) for _rid, rec, payload in jobs])
    with vc._cv:
        for (rid, rec, _p), ok in zip(jobs, res):
            if ok and rid in _notified:
                _notified[rid]["done"].add(rec.get("endpoint"))
    print("[PWA] push: call alert -> %d/%d device(s) reached" % (sum(res), len(res)))


def _push_worker():
    while True:
        _kick.wait(5)                       # cheap: returns at once when no call is running
        _kick.clear()
        try:
            _scan_rooms()
        except Exception as e:
            _plog("scan", "scan error: %s" % e, every=30)


def _hook_bump(vc):
    """videocall calls _bump() whenever rooms change; wake the push worker from there."""
    if not hasattr(vc, "_bump") or getattr(vc._bump, "_pwa", False):
        return
    orig = vc._bump

    def _bump_hook():
        orig()
        _kick.set()
    _bump_hook._pwa = True
    vc._bump = _bump_hook


# ----------------------------------------------------------------------------
# Service Worker add-on (appended to videocall.SW_JS, or served standalone as fallback)
# ----------------------------------------------------------------------------
OFFLINE_HTML = r"""<!doctype html><html><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1"><title>Byte Box</title>
<style>
body{margin:0;min-height:100vh;display:flex;align-items:center;justify-content:center;font:15px/1.6 system-ui,-apple-system,"Segoe UI",Roboto,sans-serif;background:#0f172a;color:#e2e8f0;padding:20px;box-sizing:border-box}
.c{width:min(100%,460px)}h1{font-size:20px;margin:0 0 6px}p{margin:0 0 14px;color:#94a3b8}h2{font-size:14px;margin:18px 0 4px;color:#cbd5e1}
.row{display:flex;align-items:center;gap:8px;padding:9px 0;border-top:1px solid #1e293b}
.row code{flex:1;font-size:13px;word-break:break-all;direction:ltr;text-align:start}
.dot{width:9px;height:9px;border-radius:50%;background:#64748b;flex:none}.dot.ok{background:#22c55e}.dot.no{background:#ef4444}
button{font:inherit;font-size:13px;font-weight:600;padding:8px 14px;border-radius:10px;border:1px solid #334155;background:transparent;color:inherit;cursor:pointer}
button.p{background:#3b82f6;border-color:#3b82f6;color:#fff}button:focus-visible,input:focus-visible{outline:2px solid #60a5fa;outline-offset:2px}
.add{display:flex;gap:8px;margin-top:10px}input{flex:1;min-width:0;font:inherit;font-size:14px;padding:9px 12px;border-radius:10px;border:1px solid #334155;background:#0b1220;color:inherit;direction:ltr}
#msg{min-height:22px;margin-top:12px;color:#93c5fd;font-size:13px}
</style></head><body><div class="c" id="app"></div><script>
(function () {
var LS = null; try { LS = window.localStorage; } catch (e) {}
function rd(k) { try { return LS.getItem(k); } catch (e) { return null; } }
var fa = rd('ui-lang') === 'fa';
var S = fa ? { t: '\u0627\u0631\u062a\u0628\u0627\u0637 \u0628\u0627 \u062f\u0633\u062a\u06af\u0627\u0647 \u0628\u0631\u0642\u0631\u0627\u0631 \u0646\u06cc\u0633\u062a', p: '\u0627\u06af\u0631 \u062f\u0633\u062a\u06af\u0627\u0647 \u0631\u0648\u06cc \u0627\u06cc\u0646 \u0634\u0628\u06a9\u0647 \u0622\u062f\u0631\u0633 \u062f\u06cc\u06af\u0631\u06cc \u062f\u0627\u0631\u062f (\u0645\u062b\u0644\u0627\u064b \u0647\u0627\u062a\u200c\u0627\u0633\u067e\u0627\u062a \u062e\u0648\u062f\u0634 \u06cc\u0627 \u0645\u0648\u062f\u0645)\u060c \u0622\u062f\u0631\u0633 \u0631\u0627 \u0627\u0646\u062a\u062e\u0627\u0628 \u06cc\u0627 \u0648\u0627\u0631\u062f \u06a9\u0646\u06cc\u062f.', retry: '\u062a\u0644\u0627\u0634 \u0645\u062c\u062f\u062f', open: '\u0628\u0627\u0632 \u06a9\u0631\u062f\u0646', saved: '\u0622\u062f\u0631\u0633\u200c\u0647\u0627\u06cc \u0630\u062e\u06cc\u0631\u0647\u200c\u0634\u062f\u0647', none: '\u0622\u062f\u0631\u0633 \u062f\u06cc\u06af\u0631\u06cc \u0630\u062e\u06cc\u0631\u0647 \u0646\u0634\u062f\u0647 \u0627\u0633\u062a.', ph: '\u0645\u062b\u0644\u0627\u064b 192.168.1.50', go: '\u0630\u062e\u06cc\u0631\u0647 \u0648 \u0628\u0627\u0632 \u06a9\u0631\u062f\u0646', bad: '\u06cc\u06a9 \u0622\u062f\u0631\u0633 IP \u06cc\u0627 \u0646\u0627\u0645 \u0645\u0639\u062a\u0628\u0631 \u0648\u0627\u0631\u062f \u06a9\u0646\u06cc\u062f.', found: '\u062f\u0633\u062a\u06af\u0627\u0647 \u067e\u06cc\u062f\u0627 \u0634\u062f: ', cancel: '\u0644\u063a\u0648', checking: '\u062f\u0631 \u062d\u0627\u0644 \u0628\u0631\u0631\u0633\u06cc \u0622\u062f\u0631\u0633\u200c\u0647\u0627\u2026', rm: '\u062d\u0630\u0641' }
  : { t: 'Byte Box is not reachable', p: 'If the device has a different address on this network (for example its own hotspot or your modem), pick or enter it here.', retry: 'Retry', open: 'Open', saved: 'Saved addresses', none: 'No other saved addresses yet.', ph: 'e.g. 192.168.1.50', go: 'Save and open', bad: 'Enter a valid IP address or name.', found: 'Device found at ', cancel: 'Cancel', checking: 'Checking addresses\u2026', rm: 'Remove' };
document.documentElement.dir = fa ? 'rtl' : 'ltr';
function get() { try { return JSON.parse(rd('pwa-addrs') || '[]').filter(Boolean); } catch (e) { return []; } }
function put(a) { try { LS.setItem('pwa-addrs', JSON.stringify(a)); } catch (e) {} }
function norm(v) {
  v = (v || '').trim().replace(/\/+$/, ''); if (!v) return '';
  var m = v.match(/^(https?:)\/\//i), proto = m ? m[1].toLowerCase() : location.protocol;
  var rest = v.replace(/^https?:\/\//i, '').split('/')[0];
  if (!/^[a-z0-9]([a-z0-9.-]*[a-z0-9])?(:\d{1,5})?$/i.test(rest)) return '';
  if (rest.indexOf(':') < 0 && location.port) rest += ':' + location.port;
  return proto + '//' + rest.toLowerCase();
}
function el(t, c, x) { var e = document.createElement(t); if (c) e.className = c; if (x != null) e.textContent = x; return e; }
function go(a) { location.replace(a + '/'); }
var app = document.getElementById('app'), cancelled = false;
app.appendChild(el('h1', null, S.t)); app.appendChild(el('p', null, S.p));
var retry = el('button', 'p', S.retry); retry.onclick = function () { location.reload(); }; app.appendChild(retry);
app.appendChild(el('h2', null, S.saved));
var list = el('div'); app.appendChild(list);
var msg = el('div'); msg.id = 'msg'; msg.setAttribute('aria-live', 'polite'); app.appendChild(msg);
var add = el('div', 'add'), inp = el('input'); inp.placeholder = S.ph; inp.setAttribute('aria-label', S.ph); inp.inputMode = 'url'; inp.autocapitalize = 'off';
var gob = el('button', 'p', S.go); add.appendChild(inp); add.appendChild(gob); app.appendChild(add);
function submit() { var a = norm(inp.value); if (!a) { msg.textContent = S.bad; return; } var l = get(); if (l.indexOf(a) < 0) { l.push(a); put(l); } go(a); }
gob.onclick = submit; inp.onkeydown = function (e) { if (e.key === 'Enter') submit(); };
function probe(a, done) {
  var c = new AbortController(), t = setTimeout(function () { c.abort(); }, 4000);
  fetch(a + '/pwa/info', { mode: 'no-cors', cache: 'no-store', signal: c.signal })
    .then(function () { clearTimeout(t); done(true); }, function () { clearTimeout(t); done(false); });
}
function render() {
  list.textContent = '';
  var cur = location.origin, items = get().filter(function (a) { return a !== cur; });
  if (!items.length) { list.appendChild(el('p', null, S.none)); return; }
  msg.textContent = S.checking;
  var left = items.length, okList = [];
  items.forEach(function (a) {
    var r = el('div', 'row'), d = el('span', 'dot'), c = el('code', null, a), o = el('button', 'p', S.open), x = el('button', null, '\u00d7');
    x.title = x.ariaLabel = S.rm; x.onclick = function () { put(get().filter(function (v) { return v !== a; })); render(); };
    o.onclick = function () { go(a); };
    r.appendChild(d); r.appendChild(c); r.appendChild(o); r.appendChild(x); list.appendChild(r);
    probe(a, function (ok) {
      d.className = 'dot ' + (ok ? 'ok' : 'no'); if (ok) okList.push(a);
      if (--left) return;
      msg.textContent = '';
      if (okList.length === 1 && !cancelled) {
        msg.textContent = S.found + okList[0] + ' \u2026 ';
        var cb = el('button', null, S.cancel); cb.onclick = function () { cancelled = true; msg.textContent = ''; };
        msg.appendChild(cb);
        setTimeout(function () { if (!cancelled) go(okList[0]); }, 2500);
      }
    });
  });
}
render();
})();
</script></body></html>"""

SW_ADDON = ("""
/* ---- pwa.py: installability + "device not reachable / switch address" page ----
   Only a GET navigation to the start page ("/") is intercepted (network first, 8 s limit).
   Everything else (long-poll, uploads, downloads, API calls) never touches this worker. */
var PWA_OFFLINE = """ + json.dumps(OFFLINE_HTML) + r""";
function pwaOffline() {
  return new Response(PWA_OFFLINE, { status: 503, headers: { 'Content-Type': 'text/html; charset=utf-8', 'Cache-Control': 'no-store' } });
}
self.addEventListener('fetch', function (e) {
  var r = e.request;
  if (r.mode !== 'navigate' || r.method !== 'GET') return;
  var u = new URL(r.url);
  if (u.origin !== self.location.origin || u.pathname !== '/') return;
  var timer = new Promise(function (res) { setTimeout(function () { res(null); }, 8000); });
  e.respondWith(Promise.race([fetch(r), timer]).then(function (res) { return res || pwaOffline(); }, pwaOffline));
});
/* Web Push (alerts while the app is closed). Same tag as the in-page alert, so the two never stack. */
self.addEventListener('push', function (e) {
  var d = {};
  try { d = e.data ? e.data.json() : {}; } catch (x) { /* plain text */ }
  if (d.type === 'chat') return;                       /* chat pushes are shown by the chat part of this worker */
  var ua = self.navigator.userAgent || '';
  var strict = !/Chrome\/|Firefox\//.test(ua) || /iPhone|iPad/.test(ua);     /* Safari must always show something */
  e.waitUntil(self.clients.matchAll({ type: 'window', includeUncontrolled: true }).then(function (list) {
    if (!strict && !d.force && list.some(function (c) { return c.visibilityState === 'visible'; })) return;   /* the open page rings by itself */
    return self.registration.showNotification(d.title || 'Byte Box', {
      body: d.body || '', tag: 'elxc-call', renotify: false, requireInteraction: true, vibrate: [250, 120, 250, 120, 400],
      icon: '/pwa/icon-192.png', lang: /[\u0600-\u06FF]/.test(d.body || '') ? 'fa' : 'en', data: { url: d.url || '/?call=1' }
    });
  }));
});
""")

SW_ADDON = SW_ADDON + """
/* The browser may rotate/expire the push subscription: register the new one without opening the app. */
self.addEventListener('pushsubscriptionchange', function (e) {
  e.waitUntil((async function () {
    try {
      var old = e.oldSubscription, key = old && old.options && old.options.applicationServerKey;
      if (!key) return;
      var sub = e.newSubscription || await self.registration.pushManager.subscribe({ userVisibleOnly: true, applicationServerKey: key });
      await fetch('/pwa/push/subscribe', { method: 'POST', credentials: 'same-origin', headers: { 'Content-Type': 'application/json' },
        body: JSON.stringify({ sub: sub.toJSON(), lang: /^fa/i.test(self.navigator.language || '') ? 'fa' : 'en' }) });
    } catch (x) {}
  })());
});
"""

SW_STANDALONE = ("self.addEventListener('install', function () { self.skipWaiting(); });\n"
                 "self.addEventListener('activate', function (e) { e.waitUntil(self.clients.claim()); });\n"
                 + SW_ADDON)


# ----------------------------------------------------------------------------
# Front-end (served from /pwa/pwa.js; styles are injected by the script itself)
# ----------------------------------------------------------------------------
PWA_JS = r"""
(function () {
'use strict';
var D = document, W = window;
function safe(f) { try { return f(); } catch (e) { return undefined; } }
var TAG = D.querySelector('script[data-pwa]');
var SW_URL = (TAG && TAG.getAttribute('data-sw')) || '/call/sw.js';

/* ---------- strings (follows the app's language switch: localStorage 'ui-lang') ---------- */
var STR = {
  en: {
    b_title: 'Install the Byte Box app', b_text: 'Add it to your home screen or desktop and get alerts for incoming calls.',
    install: 'Install', later: 'Not now', setup: 'Set up', close: 'Close', pill: 'Install app',
    n_title: 'Turn on call notifications', n_text: 'Get an alert when someone starts a call. Works with the app in the background; with the app closed it needs the device to have internet.',
    n_on: 'Turn on', n_done: 'Call notifications are on.', n_test: 'You will be alerted here when a call starts.',
    n_blocked: 'Notifications are blocked. Allow them for this app in your browser or system settings.',
    installed: 'App installed. Open it from your home screen or app list.',
    g_title: 'Install the app',
    g_cert: 'Download the security certificate', g_cert_t: 'This device uses its own certificate. Your phone or computer has to trust it once; installing the app and call notifications depend on it.', g_cert_b: 'Download certificate',
    g_trust: 'Trust the certificate',
    t_android: 'Settings → Security → Encryption & credentials → Install a certificate → CA certificate, then pick the downloaded file.',
    t_ios: 'Open the downloaded file and install the profile in Settings. Then Settings → General → About → Certificate Trust Settings and switch it on.',
    t_windows: 'Open the file → Install Certificate → Local Machine → "Trusted Root Certification Authorities". Restart the browser.',
    t_mac: 'Open the file in Keychain Access (System keychain), double-click it and set Trust to "Always Trust". Restart the browser.',
    t_linux: 'Chrome: Settings → Privacy and security → Security → Manage certificates → Authorities → Import. Restart the browser.',
    g_secure: 'Open the secure address', g_secure_t: 'Continue on the https address of this device.', g_secure_b: 'Open secure address',
    g_reload: 'Reload', g_reload_t: 'Reload this page once the certificate is trusted.',
    g_inst: 'Install',
    i_ios: 'In Safari tap the Share button, then "Add to Home Screen".',
    i_android: 'Browser menu (⋮) → "Install app" or "Add to Home screen".',
    i_desktop: 'Click the install icon in the address bar, or browser menu → "Install Byte Box".',
    i_other: 'Use your browser menu to add this site as an app.',
    g_notify: 'Allow call notifications', g_notify_t: 'Open the app, sign in and accept the notification prompt. Keep the app running (it can stay minimized) to receive call alerts.',
    g_ios_note: 'On iPhone and iPad, notifications need iOS 16.4 or later and the app added to the Home Screen.',
    a_pill: 'Device address', a_title: 'Device address',
    a_text: 'If the device has a different address on this network (for example its own hotspot or your modem), pick or enter it here.',
    a_current: 'Current address', a_known: 'Saved addresses', a_open: 'Open', a_remove: 'Remove', a_none: 'No other saved addresses yet.',
    a_add: 'Add an address', a_ph: 'e.g. 192.168.1.50', a_go: 'Save and open', a_bad: 'Enter a valid IP address or name.',
    a_note: 'Each address keeps its own sign-in and notification permission, so you may need to sign in again after switching.'
  },
  fa: {
    b_title: 'اپلیکیشن Byte Box را نصب کنید', b_text: 'آن را روی صفحهٔ اصلی یا دسکتاپ اضافه کنید و اعلان تماس‌های ورودی را بگیرید.',
    install: 'نصب', later: 'بعداً', setup: 'راه‌اندازی', close: 'بستن', pill: 'نصب اپلیکیشن',
    n_title: 'اعلان تماس را روشن کنید', n_text: 'وقتی کسی تماس را شروع کرد اعلان بگیرید. با برنامهٔ بازِ پس‌زمینه کار می‌کند؛ با برنامهٔ بسته، دستگاه باید اینترنت داشته باشد.',
    n_on: 'روشن کردن', n_done: 'اعلان تماس روشن شد.', n_test: 'با شروع هر تماس، همین‌جا اعلان می‌گیرید.',
    n_blocked: 'اعلان‌ها مسدود است. در تنظیمات مرورگر یا سیستم برای این برنامه اجازه بدهید.',
    installed: 'برنامه نصب شد. از صفحهٔ اصلی یا لیست برنامه‌ها بازش کنید.',
    g_title: 'نصب اپلیکیشن',
    g_cert: 'دانلود گواهی امنیتی', g_cert_t: 'این دستگاه گواهی اختصاصی خودش را دارد. گوشی یا کامپیوتر شما باید یک بار آن را معتبر بداند؛ نصب برنامه و اعلان تماس به آن وابسته است.', g_cert_b: 'دانلود گواهی',
    g_trust: 'معتبر کردن گواهی',
    t_android: 'تنظیمات ← امنیت ← رمزگذاری و اعتبارنامه‌ها ← نصب گواهی ← گواهی CA، سپس فایل دانلودشده را انتخاب کنید.',
    t_ios: 'فایل دانلودشده را باز کنید و پروفایل را در تنظیمات نصب کنید. سپس تنظیمات ← عمومی ← دربارهٔ ← Certificate Trust Settings را روشن کنید.',
    t_windows: 'فایل را باز کنید ← Install Certificate ← Local Machine ← «Trusted Root Certification Authorities». مرورگر را ببندید و دوباره باز کنید.',
    t_mac: 'فایل را در Keychain Access (کلیدسانج System) باز کنید، روی آن دوبار کلیک کنید و Trust را روی «Always Trust» بگذارید. مرورگر را دوباره باز کنید.',
    t_linux: 'کروم: Settings ← Privacy and security ← Security ← Manage certificates ← Authorities ← Import. مرورگر را دوباره باز کنید.',
    g_secure: 'باز کردن آدرس امن', g_secure_t: 'ادامه را روی آدرس https این دستگاه انجام دهید.', g_secure_b: 'باز کردن آدرس امن',
    g_reload: 'بارگذاری مجدد', g_reload_t: 'بعد از معتبر شدن گواهی، این صفحه را دوباره بارگذاری کنید.',
    g_inst: 'نصب',
    i_ios: 'در سافاری روی دکمهٔ اشتراک‌گذاری بزنید، سپس «Add to Home Screen».',
    i_android: 'منوی مرورگر (⋮) ← «Install app» یا «Add to Home screen».',
    i_desktop: 'روی آیکن نصب در نوار آدرس بزنید، یا منوی مرورگر ← «Install Byte Box».',
    i_other: 'از منوی مرورگر این سایت را به‌عنوان برنامه اضافه کنید.',
    g_notify: 'اجازهٔ اعلان تماس', g_notify_t: 'برنامه را باز کنید، وارد شوید و اجازهٔ اعلان را بپذیرید. برنامه باید در حال اجرا باشد (می‌تواند کوچک‌شده باشد) تا اعلان تماس برسد.',
    g_ios_note: 'در آیفون و آیپد، اعلان به iOS نسخهٔ ۱۶٫۴ یا بالاتر و اضافه‌شدن برنامه به Home Screen نیاز دارد.',
    a_pill: 'آدرس دستگاه', a_title: 'آدرس دستگاه',
    a_text: 'اگر دستگاه روی این شبکه آدرس دیگری دارد (مثلاً هات‌اسپات خودش یا مودم)، آدرس را انتخاب یا وارد کنید.',
    a_current: 'آدرس فعلی', a_known: 'آدرس‌های ذخیره‌شده', a_open: 'باز کردن', a_remove: 'حذف', a_none: 'آدرس دیگری ذخیره نشده است.',
    a_add: 'افزودن آدرس', a_ph: 'مثلاً 192.168.1.50', a_go: 'ذخیره و باز کردن', a_bad: 'یک آدرس IP یا نام معتبر وارد کنید.',
    a_note: 'هر آدرس ورود و اجازهٔ اعلان جداگانه دارد؛ بعد از تغییر آدرس ممکن است لازم باشد دوباره وارد شوید.'
  }
};
function lang() { return safe(function () { return W.localStorage.getItem('ui-lang') === 'fa' ? 'fa' : 'en'; }) || 'en'; }
function T(k) { return (STR[lang()] && STR[lang()][k]) || STR.en[k] || k; }

/* ---------- environment ---------- */
var UA = navigator.userAgent || '', PLAT = navigator.platform || '';
var IOS = /iPad|iPhone|iPod/.test(UA) || (PLAT === 'MacIntel' && navigator.maxTouchPoints > 1);
var ANDROID = /Android/i.test(UA);
var OS = IOS ? 'ios' : ANDROID ? 'android' : /Win/i.test(PLAT) ? 'windows' : /Mac/i.test(PLAT) ? 'mac' : 'linux';
var CHROMIUM = /Chrome\//.test(UA) && !IOS;
var STANDALONE = !!safe(function () {
  return ['standalone', 'minimal-ui', 'window-controls-overlay'].some(function (m) { return W.matchMedia('(display-mode: ' + m + ')').matches; }) || navigator.standalone === true;
});
var LOGGED_IN = typeof W.SERVER_IS_ADMIN !== 'undefined';     /* set only by the main page (authenticated) */

var deferred = null, info = null, swState = 'pending', bar = null, pill = null;

/* ---------- tiny storage helpers ---------- */
function getN(k) { return +(safe(function () { return W.localStorage.getItem(k); }) || 0); }
function setN(k) { safe(function () { W.localStorage.setItem(k, String(Date.now())); }); }
function recent(k, days) { return Date.now() - getN(k) < days * 864e5; }

/* ---------- DOM helpers ---------- */
function h(tag, cls, text) { var e = D.createElement(tag); if (cls) e.className = cls; if (text != null) e.textContent = text; return e; }
function dirOf(e) { e.dir = lang() === 'fa' ? 'rtl' : 'ltr'; return e; }
function btn(label, cls, fn) { var b = h('button', 'bbpwa-btn ' + cls, label); b.type = 'button'; b.onclick = fn; return b; }

var CSS = '.bbpwa-bar{position:fixed;z-index:100040;inset-inline:0;margin:0 auto;bottom:calc(14px + env(safe-area-inset-bottom,0px));width:min(94vw,480px);display:flex;align-items:center;gap:12px;padding:12px 14px;background:var(--panel,#fff);color:var(--muted,#334155);border:1px solid var(--border-light,#e2e8f0);border-radius:var(--radius-sm,12px);box-shadow:0 18px 40px -12px rgba(0,0,0,.4);font:14px/1.5 system-ui,-apple-system,"Segoe UI",Roboto,sans-serif}' +
  '.bbpwa-bar img{width:40px;height:40px;border-radius:10px;flex:none}.bbpwa-tx{flex:1;min-width:0}.bbpwa-tx b{display:block;color:var(--accent,#2563eb)}.bbpwa-tx span{font-size:13px;color:var(--muted-2,#64748b)}' +
  '.bbpwa-act{display:flex;flex-direction:column;gap:6px;flex:none}' +
  '.bbpwa-btn{font:inherit;font-size:13px;font-weight:600;padding:7px 14px;border-radius:10px;cursor:pointer;border:1px solid var(--border-light,#e2e8f0);background:transparent;color:var(--muted,#334155)}' +
  '.bbpwa-btn.p{background:var(--accent,#2563eb);border-color:var(--accent,#2563eb);color:#fff}.bbpwa-btn:focus-visible{outline:2px solid var(--accent,#2563eb);outline-offset:2px}' +
  '.bbpwa-back{position:fixed;inset:0;z-index:100060;background:rgba(0,0,0,.55);display:flex;align-items:center;justify-content:center;padding:16px}' +
  '.bbpwa-modal{width:min(94vw,520px);max-height:88vh;overflow:auto;background:var(--panel,#fff);color:var(--muted,#334155);border:1px solid var(--border-light,#e2e8f0);border-radius:var(--radius,16px);padding:22px;font:14px/1.6 system-ui,-apple-system,"Segoe UI",Roboto,sans-serif}' +
  '.bbpwa-modal h3{margin:0 0 14px;color:var(--accent,#2563eb);font-size:18px}.bbpwa-modal ol{margin:0;padding:0;list-style:none;counter-reset:s}' +
  '.bbpwa-modal li{counter-increment:s;padding:12px 0;border-top:1px solid var(--border-light,#e2e8f0);display:grid;grid-template-columns:28px 1fr;gap:4px 10px}' +
  '.bbpwa-modal li::before{content:counter(s);grid-row:span 3;width:24px;height:24px;border-radius:50%;background:var(--accent,#2563eb);color:#fff;font-size:12px;font-weight:700;display:grid;place-items:center}' +
  '.bbpwa-modal li b{color:var(--muted,#334155)}.bbpwa-modal li p{margin:0;font-size:13px;color:var(--muted-2,#64748b)}.bbpwa-modal li a.bbpwa-btn,.bbpwa-modal li button.bbpwa-btn{justify-self:start;margin-top:6px;text-decoration:none}' +
  '.bbpwa-row{display:flex;align-items:center;gap:8px;padding:8px 0;border-top:1px solid var(--border-light,#e2e8f0)}.bbpwa-row code{flex:1;min-width:0;font-size:13px;word-break:break-all;direction:ltr;text-align:start}.bbpwa-add{display:flex;gap:8px;margin-top:8px}.bbpwa-in{flex:1;min-width:0;font:inherit;font-size:14px;padding:9px 12px;border-radius:10px;border:1px solid var(--border-light,#e2e8f0);background:transparent;color:inherit;direction:ltr}.bbpwa-err{color:#dc2626;font-size:12px;min-height:16px;margin:6px 0 0}' +
  '.bbpwa-foot{display:flex;justify-content:flex-end;margin-top:14px}.bbpwa-note{font-size:12px;color:var(--muted-2,#64748b);margin:12px 0 0}' +
  '@media(prefers-reduced-motion:no-preference){.bbpwa-bar{animation:bbpwa-in .25s ease}@keyframes bbpwa-in{from{opacity:0;transform:translateY(8px)}}}';

function injectCss() { if (D.getElementById('bbpwa-css')) return; var s = h('style'); s.id = 'bbpwa-css'; s.textContent = CSS; D.head.appendChild(s); }

/* ---------- banner ---------- */
function hideBar() { if (bar) { bar.remove(); bar = null; } }
function showBar(title, text, actions) {
  hideBar(); injectCss();
  bar = dirOf(h('div', 'bbpwa-bar')); bar.setAttribute('role', 'region'); bar.setAttribute('aria-label', title);
  var img = h('img'); img.src = '/pwa/icon-192.png'; img.alt = '';
  var tx = h('div', 'bbpwa-tx'); tx.appendChild(h('b', null, title)); if (text) tx.appendChild(h('span', null, text));
  var act = h('div', 'bbpwa-act'); actions.forEach(function (a) { act.appendChild(a); });
  bar.appendChild(img); bar.appendChild(tx); if (actions.length) bar.appendChild(act);
  D.body.appendChild(bar);
}
function flash(text) { showBar(text, '', []); setTimeout(hideBar, 4500); }

/* ---------- service worker (same URL + scope as videocall.py, so both share one registration) ---------- */
function regSW() {
  if (!('serviceWorker' in navigator) || !W.isSecureContext) { swState = 'none'; return Promise.resolve(null); }
  return navigator.serviceWorker.register(SW_URL, { scope: '/' }).then(function (r) { swState = 'ok'; return r; },
    function (e) { swState = 'failed'; console.warn('[pwa] service worker', e); return null; });
}

/* ---------- what can we offer right now? ---------- */
function needsSetup() {
  if (!W.isSecureContext) return !!(info && info.https_running && info.https_port);
  return CHROMIUM && swState === 'failed';          /* secure page but the browser rejected the worker: certificate not trusted */
}
function mode() {
  if (STANDALONE) return null;
  if (deferred) return 'native';
  if (IOS) return 'ios';
  if (needsSetup()) return 'setup';
  return null;
}
function secureUrl() { return 'https://' + location.hostname + (info.https_port === 443 ? '' : ':' + info.https_port) + '/'; }

function install() {
  if (!deferred) { openGuide(); return; }
  var d = deferred; deferred = null;
  d.prompt();
  Promise.resolve(d.userChoice).then(function (c) { if (!c || c.outcome !== 'accepted') setN('pwa-dismiss'); refresh(); });
  hideBar();
}
function dismiss() { setN('pwa-dismiss'); hideBar(); }

function maybeBanner() {
  var m = mode();
  if (!m || recent('pwa-dismiss', 7) || bar || D.querySelector('.bbpwa-back')) return;
  if (m === 'native') showBar(T('b_title'), T('b_text'), [btn(T('install'), 'p', install), btn(T('later'), '', dismiss)]);
  else showBar(T('b_title'), T('b_text'), [btn(m === 'ios' ? T('install') : T('setup'), 'p', function () { hideBar(); openGuide(); }), btn(T('later'), '', dismiss)]);
}

/* permanent entry point next to the language switch (copies its look, so it fits both pages):
   browser tab -> install button, installed app -> device-address button */
var pillBound = false;
function updatePill() {
  var lt = D.getElementById('langToggle');
  if (!lt) return;
  var want = STANDALONE ? 'addr' : (mode() ? 'install' : null);
  if (!want) { if (pill) { pill.remove(); pill = null; } return; }
  if (pill && pill.getAttribute('data-k') === want) return;
  if (pill) pill.remove();
  pill = h('button', lt.className, want === 'addr' ? '\uD83C\uDF10' : '\uD83D\uDCF2'); pill.type = 'button'; pill.id = 'bbpwa-pill'; pill.setAttribute('data-k', want);
  pill.onclick = want === 'addr' ? openAddr : install;
  lt.parentNode.insertBefore(pill, lt);
  labelPill();
  if (!pillBound) { pillBound = true; lt.addEventListener('click', function () { hideBar(); setTimeout(labelPill, 0); }); }
}
function labelPill() { if (!pill) return; var t = T(pill.getAttribute('data-k') === 'addr' ? 'a_pill' : 'pill'); pill.title = t; pill.setAttribute('aria-label', t); }
function refresh() { updatePill(); }

/* ---------- step-by-step guide ---------- */
function closeGuide() { var b = D.querySelector('.bbpwa-back'); if (b) b.remove(); }
function step(ol, title, text, el) {
  var li = h('li'); li.appendChild(h('b', null, title)); li.appendChild(h('p', null, text)); if (el) li.appendChild(el); ol.appendChild(li);
}
function openGuide() {
  closeGuide(); hideBar(); injectCss();
  var back = h('div', 'bbpwa-back'), m = dirOf(h('div', 'bbpwa-modal'));
  m.setAttribute('role', 'dialog'); m.setAttribute('aria-modal', 'true'); m.setAttribute('aria-label', T('g_title'));
  m.appendChild(h('h3', null, T('g_title')));
  var ol = h('ol');
  if (needsSetup() || (IOS && !W.isSecureContext)) {
    var dl = h('a', 'bbpwa-btn p', T('g_cert_b')); dl.href = '/pwa/ca.crt'; dl.setAttribute('download', 'eleXify-ByteBox-CA.crt');
    step(ol, T('g_cert'), T('g_cert_t'), dl);
    step(ol, T('g_trust'), T('t_' + OS));
    if (!W.isSecureContext && info && info.https_running) {
      var go = h('a', 'bbpwa-btn p', T('g_secure_b')); go.href = secureUrl();
      step(ol, T('g_secure'), T('g_secure_t'), go);
    } else {
      step(ol, T('g_reload'), T('g_reload_t'), btn(T('g_reload'), 'p', function () { location.reload(); }));
    }
  }
  step(ol, T('g_inst'), T(IOS ? 'i_ios' : ANDROID ? 'i_android' : CHROMIUM ? 'i_desktop' : 'i_other'));
  step(ol, T('g_notify'), T('g_notify_t'));
  m.appendChild(ol);
  if (IOS) m.appendChild(h('p', 'bbpwa-note', T('g_ios_note')));
  var foot = h('div', 'bbpwa-foot'); foot.appendChild(btn(T('close'), '', closeGuide)); m.appendChild(foot);
  back.appendChild(m);
  back.addEventListener('click', function (e) { if (e.target === back) closeGuide(); });
  D.body.appendChild(back);
  var first = m.querySelector('a,button'); if (first) first.focus();
}
D.addEventListener('keydown', function (e) { if (e.key === 'Escape') closeGuide(); });

/* ---------- device address (installed app): switch between hotspot / modem addresses ---------- */
function normAddr(v) {
  v = (v || '').trim().replace(/\/+$/, ''); if (!v) return '';
  var m = v.match(/^(https?:)\/\//i), proto = m ? m[1].toLowerCase() : location.protocol;
  var rest = v.replace(/^https?:\/\//i, '').split('/')[0];
  if (!/^[a-z0-9]([a-z0-9.-]*[a-z0-9])?(:\d{1,5})?$/i.test(rest)) return '';
  if (rest.indexOf(':') < 0 && location.port) rest += ':' + location.port;
  return proto + '//' + rest.toLowerCase();
}
function getAddrs() { return safe(function () { return JSON.parse(W.localStorage.getItem('pwa-addrs') || '[]').filter(Boolean); }) || []; }
function putAddrs(a) { safe(function () { W.localStorage.setItem('pwa-addrs', JSON.stringify(a.filter(function (v, i) { return a.indexOf(v) === i; }))); }); }
/* remember this device's other addresses (only for LAN / .local origins, never for a tunnel domain) */
function learnAddrs() {
  if (!info || !(/^(\d{1,3}\.){3}\d{1,3}$/.test(location.hostname) || /\.local$/i.test(location.hostname))) return;
  var port = location.port ? ':' + location.port : '', list = getAddrs(), add = [location.origin];
  (info.ips || []).forEach(function (ip) { add.push(location.protocol + '//' + ip + port); });
  if (info.mdns) add.push(location.protocol + '//' + info.mdns + port);
  add.forEach(function (a) { if (list.indexOf(a) < 0) list.push(a); });
  putAddrs(list);
}
function gotoAddr(a) { location.href = a + '/'; }
function openAddr() {
  closeGuide(); hideBar(); injectCss(); learnAddrs();
  var back = h('div', 'bbpwa-back'), m = dirOf(h('div', 'bbpwa-modal'));
  m.setAttribute('role', 'dialog'); m.setAttribute('aria-modal', 'true'); m.setAttribute('aria-label', T('a_title'));
  m.appendChild(h('h3', null, T('a_title'))); m.appendChild(h('p', null, T('a_text')));
  var cur = h('div', 'bbpwa-row'); cur.appendChild(h('b', null, T('a_current'))); cur.appendChild(h('code', null, location.origin)); m.appendChild(cur);
  m.appendChild(h('b', null, T('a_known')));
  var list = h('div'); m.appendChild(list);
  function draw() {
    list.textContent = '';
    var items = getAddrs().filter(function (a) { return a !== location.origin; });
    if (!items.length) { list.appendChild(h('p', 'bbpwa-note', T('a_none'))); return; }
    items.forEach(function (a) {
      var r = h('div', 'bbpwa-row'), x = btn('\u00d7', '', function () { putAddrs(getAddrs().filter(function (v) { return v !== a; })); draw(); });
      x.title = T('a_remove'); x.setAttribute('aria-label', T('a_remove') + ' ' + a);
      r.appendChild(h('code', null, a)); r.appendChild(btn(T('a_open'), 'p', function () { gotoAddr(a); })); r.appendChild(x); list.appendChild(r);
    });
  }
  draw();
  m.appendChild(h('b', null, T('a_add')));
  var row = h('div', 'bbpwa-add'), inp = h('input', 'bbpwa-in'), err = h('p', 'bbpwa-err');
  inp.placeholder = T('a_ph'); inp.setAttribute('aria-label', T('a_add')); inp.inputMode = 'url'; inp.autocapitalize = 'off';
  function submit() { var a = normAddr(inp.value); if (!a) { err.textContent = T('a_bad'); return; } var l = getAddrs(); l.push(a); putAddrs(l); gotoAddr(a); }
  inp.onkeydown = function (e) { if (e.key === 'Enter') submit(); };
  row.appendChild(inp); row.appendChild(btn(T('a_go'), 'p', submit)); m.appendChild(row); m.appendChild(err);
  m.appendChild(h('p', 'bbpwa-note', T('a_note')));
  var foot = h('div', 'bbpwa-foot'); foot.appendChild(btn(T('close'), '', closeGuide)); m.appendChild(foot);
  back.appendChild(m); back.addEventListener('click', function (e) { if (e.target === back) closeGuide(); });
  D.body.appendChild(back); inp.focus();
}

/* ---------- Web Push: alerts while the app is closed (device needs internet; server side is optional) ---------- */
function b64u(s) {
  var b = (s + '='.repeat((4 - s.length % 4) % 4)).replace(/-/g, '+').replace(/_/g, '/'), r = atob(b), o = new Uint8Array(r.length);
  for (var i = 0; i < r.length; i++) o[i] = r.charCodeAt(i);
  return o;
}
function sameKey(sub, key) {
  var k = sub.options && sub.options.applicationServerKey; if (!k) return true;
  var a = new Uint8Array(k), b = b64u(key); if (a.length !== b.length) return false;
  for (var i = 0; i < a.length; i++) if (a[i] !== b[i]) return false;
  return true;
}
function syncPush() {
  if (!LOGGED_IN || !info || !info.push || !info.push_key) return Promise.resolve();
  if (!('PushManager' in W) || !W.isSecureContext || !('Notification' in W) || Notification.permission !== 'granted' || !('serviceWorker' in navigator)) return Promise.resolve();
  return navigator.serviceWorker.ready.then(function (reg) {
    return reg.pushManager.getSubscription().then(function (sub) {
      if (sub && !sameKey(sub, info.push_key)) return sub.unsubscribe().then(function () { return null; });
      return sub;
    }).then(function (sub) {
      return sub || reg.pushManager.subscribe({ userVisibleOnly: true, applicationServerKey: b64u(info.push_key) });
    }).then(function (sub) {
      var stamp = sub.endpoint + '|' + lang(), last = safe(function () { return W.localStorage.getItem('pwa-push'); }) || '';
      if (last.split('@')[0] === stamp && Date.now() - +(last.split('@')[1] || 0) < 864e5) return;     /* already registered today */
      return fetch('/pwa/push/subscribe', { method: 'POST', headers: { 'Content-Type': 'application/json' }, credentials: 'same-origin',
        body: JSON.stringify({ sub: sub.toJSON(), lang: lang() }) }).then(function (r) {
        if (r.ok) safe(function () { W.localStorage.setItem('pwa-push', stamp + '@' + Date.now()); });
      });
    });
  }).catch(function (e) { console.warn('[pwa] push', e); });
}
/* permission may be granted from videocall's own prompt too, so watch for it */
safe(function () { if (navigator.permissions && navigator.permissions.query) navigator.permissions.query({ name: 'notifications' }).then(function (p) { p.onchange = syncPush; }); });

/* ---------- installed app: call notifications ---------- */
function testNotify() {
  return navigator.serviceWorker.ready.then(function (reg) {
    return reg.showNotification('Byte Box', { body: T('n_test'), icon: '/pwa/icon-192.png', tag: 'bbpwa-test', lang: lang(), dir: lang() === 'fa' ? 'rtl' : 'ltr' });
  }).catch(function () {});
}
function askNotif() {
  hideBar();
  Promise.resolve(Notification.requestPermission()).then(function (p) {
    if (p === 'granted') { syncPush(); testNotify(); flash(T('n_done')); }
    else if (p === 'denied') flash(T('n_blocked'));
  });
}
function offerNotif() {
  if (!LOGGED_IN || !('Notification' in W) || !W.isSecureContext || Notification.permission !== 'default') return;
  if (recent('pwa-notif-dismiss', 3)) return;
  showBar(T('n_title'), T('n_text'), [btn(T('n_on'), 'p', askNotif), btn(T('later'), '', function () { setN('pwa-notif-dismiss'); hideBar(); })]);
}

/* ---------- boot ---------- */
W.addEventListener('beforeinstallprompt', function (e) {
  e.preventDefault(); deferred = e;
  safe(function () { W.localStorage.removeItem('pwa-installed'); });
  refresh(); maybeBanner();
});
W.addEventListener('appinstalled', function () {
  deferred = null; setN('pwa-installed'); hideBar(); refresh(); flash(T('installed'));
});

function boot() {
  injectCss();
  if (STANDALONE) {
    regSW().then(function () { setTimeout(offerNotif, 1500); });
    fetch('/pwa/info', { cache: 'no-store' }).then(function (r) { return r.json(); }).catch(function () { return null; })
      .then(function (i) { info = i; learnAddrs(); syncPush(); });
    refresh();
    return;
  }
  Promise.all([
    regSW(),
    fetch('/pwa/info', { cache: 'no-store' }).then(function (r) { return r.json(); }).catch(function () { return null; })
  ]).then(function (res) { info = res[1]; learnAddrs(); refresh(); syncPush(); });
  setTimeout(function () { refresh(); maybeBanner(); }, 3500);     /* iOS / setup cases: no browser event will ever fire */
}
if (D.readyState === 'loading') D.addEventListener('DOMContentLoaded', boot); else boot();
})();
"""

ASSET_VER = hashlib.sha1((PWA_JS + SW_ADDON + PWA_VERSION).encode("utf-8")).hexdigest()[:10]

HEAD_TAGS = (
    '<link rel="manifest" href="/manifest.webmanifest">'
    '<link rel="icon" type="image/png" href="/pwa/icon-192.png">'
    '<link rel="apple-touch-icon" href="/pwa/apple-touch-icon.png">'
    '<meta name="theme-color" content="#f8fafc" media="(prefers-color-scheme: light)">'
    '<meta name="theme-color" content="#0f172a" media="(prefers-color-scheme: dark)">'
    '<meta name="mobile-web-app-capable" content="yes">'
    '<meta name="apple-mobile-web-app-capable" content="yes">'
    '<meta name="apple-mobile-web-app-title" content="Byte Box">'
)


# ----------------------------------------------------------------------------
# Guarded patches of videocall.py (runtime only; the file itself is never edited)
# ----------------------------------------------------------------------------
def _patch_videocall():
    global SW_URL
    vc = sys.modules.get("videocall")
    if vc is None or not hasattr(vc, "SW_JS") or not hasattr(vc, "WIDGET_JS"):
        print("[PWA] videocall not loaded: serving its own service worker at /pwa/sw.js (no call alerts)")
        SW_URL = "/pwa/sw.js"
        return vc
    if "pwa.py" not in vc.SW_JS and "addEventListener('fetch'" not in vc.SW_JS:
        vc.SW_JS = vc.SW_JS + "\n" + SW_ADDON
    else:
        print("[PWA] service worker patch skipped (already has a fetch handler)")
    needle = "const opts = { body: body, tag: o.tag || 'elxc',"
    if needle in vc.WIDGET_JS and "/pwa/icon-192.png" not in vc.WIDGET_JS:
        vc.WIDGET_JS = vc.WIDGET_JS.replace(needle, needle + " icon: '/pwa/icon-192.png',")
        try:
            vc.ASSET_VER = hashlib.sha1((vc.WIDGET_JS + vc.WIDGET_CSS).encode("utf-8")).hexdigest()[:10]
        except Exception:
            pass
    elif needle not in vc.WIDGET_JS:
        print("[PWA] notification icon patch skipped (videocall.py text changed)")
    return vc


# ----------------------------------------------------------------------------
# Routes
# ----------------------------------------------------------------------------
def _install(app):
    public = _G.get("PUBLIC_PATHS")
    paths = {"/manifest.webmanifest", "/pwa/pwa.js", "/pwa/info", "/pwa/ca.crt", "/pwa/sw.js", SW_URL}
    paths.update("/pwa/" + n for n in ICONS)
    if isinstance(public, set):
        public.update(paths)
    else:
        raise RuntimeError("host app has no PUBLIC_PATHS set; the login gate would block the manifest")

    @app.route("/manifest.webmanifest")
    def pwa_manifest():
        r = Response(json.dumps(_manifest(), ensure_ascii=False), mimetype="application/manifest+json")
        r.headers["Cache-Control"] = "no-cache"
        return r

    @app.route("/pwa/<name>.png")
    def pwa_icon(name):
        fname = name + ".png"
        if fname not in ICONS:
            return Response("Not found", status=404)
        r = Response(_icon_bytes(fname), mimetype="image/png")
        r.headers["Cache-Control"] = "public, max-age=86400"
        return r

    @app.route("/pwa/pwa.js")
    def pwa_js():
        r = Response(PWA_JS, mimetype="application/javascript")
        r.headers["Content-Type"] = "application/javascript; charset=utf-8"
        r.headers["Cache-Control"] = ("public, max-age=31536000, immutable" if request.args.get("v") == ASSET_VER else "no-cache")
        return r

    @app.route("/pwa/sw.js")
    def pwa_sw():
        r = Response(SW_STANDALONE, mimetype="application/javascript")
        r.headers["Content-Type"] = "application/javascript; charset=utf-8"
        r.headers["Service-Worker-Allowed"] = "/"
        r.headers["Cache-Control"] = "no-cache"
        return r

    @app.route("/pwa/ca.crt")
    def pwa_ca():
        p = os.path.join(_G["SETTINGS_DIR"], "call_tls", "ca.crt")
        if not os.path.exists(p):
            return Response("Certificate not created yet. Try again in a minute.", status=404)
        with open(p, "rb") as f:
            data = f.read()
        r = Response(data, mimetype="application/x-x509-ca-cert")
        r.headers["Content-Disposition"] = 'attachment; filename="eleXify-ByteBox-CA.crt"'
        r.headers["Cache-Control"] = "no-cache"
        return r

    @app.route("/pwa/info")
    def pwa_info():
        vc = sys.modules.get("videocall")
        https = dict(getattr(vc, "_https", {}) or {})
        port = int(https.get("port") or 0)
        if not port:
            try:
                port = int(vc._load_cfg().get("https_port") or 0)
            except Exception:
                port = 0
        r = jsonify(ok=True, https_running=bool(https.get("running")), https_port=port,
                    ca=os.path.exists(os.path.join(_G["SETTINGS_DIR"], "call_tls", "ca.crt")), sw=SW_URL,
                    ips=_local_ips(), mdns=_mdns_name(),
                    push=bool(sys.modules.get("videocall") and _push_init()), push_key=_push["pub"] if _push["ok"] else "")
        r.headers["Cache-Control"] = "no-store"
        return r


    def _json_ident():
        vc = sys.modules.get("videocall")
        if vc is None or not request.is_json or not _push_init():
            return None, (jsonify(ok=False, msg="push unavailable"), 400)
        ident = vc._identity()
        if not ident:
            return None, (jsonify(ok=False, msg="login required"), 401)
        return ident, None

    @app.route("/pwa/push/subscribe", methods=["POST"])
    def pwa_push_subscribe():
        ident, err = _json_ident()
        if err:
            return err
        b = request.get_json(silent=True) or {}
        sub = b.get("sub") or {}
        ep, keys = sub.get("endpoint"), sub.get("keys") or {}
        if not _endpoint_ok(ep) or not _b64ok(keys.get("p256dh"), 200) or not _b64ok(keys.get("auth"), 64):
            return jsonify(ok=False, msg="bad subscription"), 400
        rec = {"endpoint": ep, "keys": {"p256dh": keys["p256dh"], "auth": keys["auth"]},
               "uid": ident["uid"], "role": ident["role"], "cid": ident["cid"],
               "lang": "fa" if b.get("lang") == "fa" else "en", "ts": int(time.time())}
        with _subs_lock:
            d = _load_subs()
            if ep not in d and len(d) >= MAX_SUBS:
                oldest = min(d, key=lambda k: d[k].get("ts", 0))
                d.pop(oldest, None)
            d[ep] = rec                     # same device, new login -> replaces the old owner
            _save_subs(d)
        return jsonify(ok=True)

    @app.route("/pwa/push/status")
    def pwa_push_status():
        vc = sys.modules.get("videocall")
        ident = vc._identity() if vc is not None else None
        if not ident:
            return jsonify(ok=False, msg="login required"), 401
        try:
            import pywebpush  # noqa: F401
            have = True
        except Exception:
            have = False
        with _subs_lock:
            subs = list(_load_subs().values())
        mine = [x for x in subs if x.get("uid") == ident["uid"]]
        return jsonify(ok=True, pywebpush_installed=have, push_ready=bool(_push_init()), worker_started=bool(_push.get("worker")),
                       contact=_push["contact"], subscriptions_total=len(subs), my_subscriptions=len(mine),
                       my_hosts=[urlparse(x["endpoint"]).hostname for x in mine], last_results=list(_last),
                       server_time=time.strftime("%Y-%m-%d %H:%M:%S"), clock=dict(_clock))

    @app.route("/pwa/clock")
    def pwa_clock():
        """Open while logged in: checks the device clock against the internet right now and fixes it if needed."""
        vc = sys.modules.get("videocall")
        if vc is None or not vc._identity():
            return jsonify(ok=False, msg="login required"), 401
        got = _sync_clock(force=True)
        return jsonify(ok=got, clock=dict(_clock), server_time=time.strftime("%Y-%m-%d %H:%M:%S"))

    @app.route("/pwa/push/test")
    def pwa_push_test():
        """Open https://YOUR-SUBDOMAIN/pwa/push/test while logged in (after closing the app) to push a test alert."""
        vc = sys.modules.get("videocall")
        ident = vc._identity() if vc is not None else None
        if not ident:
            return jsonify(ok=False, msg="login required"), 401
        if not _push_init():
            return jsonify(ok=False, msg="push unavailable: run  pip3 install pywebpush  and restart the app"), 400
        with _subs_lock:
            mine = [x for x in _load_subs().values() if x.get("uid") == ident["uid"]]
        if not mine:
            return jsonify(ok=False, msg="this account has no push subscription yet: open the installed app, allow notifications, wait 10 s, then retry"), 404
        res = _send_many([(x, {"type": "test", "force": True, "title": "Byte Box", "body": "Push test OK", "url": "/?call=1"}) for x in mine])
        return jsonify(ok=any(res), sent=sum(res), of=len(res), last_results=list(_last)[-len(mine):])

    @app.route("/pwa/push/unsubscribe", methods=["POST"])
    def pwa_push_unsubscribe():
        ident, err = _json_ident()
        if err:
            return err
        ep = (request.get_json(silent=True) or {}).get("endpoint")
        with _subs_lock:
            d = _load_subs()
            if ep in d and d[ep].get("uid") == ident["uid"]:
                d.pop(ep, None)
                _save_subs(d)
        return jsonify(ok=True)

    @app.after_request
    def _pwa_inject(resp):
        try:
            if request.path != "/" or request.method != "GET" or resp.status_code != 200:
                return resp
            if resp.mimetype != "text/html" or resp.direct_passthrough:
                return resp
            html = resp.get_data(as_text=True)
            if "data-pwa" in html or "</head>" not in html or "</body>" not in html:
                return resp
            i = html.find("</head>")
            html = html[:i] + HEAD_TAGS + html[i:]
            j = html.rfind("</body>")
            tag = '<script defer data-pwa data-sw="%s" src="/pwa/pwa.js?v=%s"></script>' % (SW_URL, ASSET_VER)
            resp.set_data(html[:j] + tag + html[j:])
        except Exception as e:
            print("[PWA] inject skipped:", e)
        return resp


# ----------------------------------------------------------------------------
# Public entry point
# ----------------------------------------------------------------------------
def init_pwa(app, host_globals):
    """Called once from the app file:  pwa.init_pwa(app, globals())"""
    global _G
    missing = [k for k in ("SETTINGS_DIR", "PUBLIC_PATHS") if k not in host_globals]
    if missing:
        raise RuntimeError("host app is missing: " + ", ".join(missing))
    _G = host_globals
    vc = _patch_videocall()
    _install(app)
    if vc is not None and _push_init():
        _hook_bump(vc)
        threading.Thread(target=_push_worker, daemon=True).start()
        _push["worker"] = True
        print("[PWA] push: ready (contact %s, %d saved device(s))" % (_push["contact"], len(_load_subs())))
    threading.Thread(target=_clock_worker, daemon=True).start()
    threading.Thread(target=_warm_icons, daemon=True).start()
    print("[PWA] install support ready (/manifest.webmanifest, /pwa/*)")
