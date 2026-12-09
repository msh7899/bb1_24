#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
videocall.py  —  Video / Audio conference module for eleXify Byte Box (bb1005.py)
==============================================================================

نصب (Install)
-------------
1) این فایل را کنار bb1005.py (و assistant.py) قرار دهید.
2) در انتهای bb1005.py، درست بعد از «assistant.init_assistant(app, globals())» این سه خط را اضافه کنید
   (در فایل همراه، از قبل اضافه شده است):

       try:
           import videocall
           videocall.init_videocall(app, globals())
       except Exception as _e:
           print("[CALL] videocall disabled:", _e)

معماری (Architecture)
---------------------
* تصویر و صدا مستقیماً بین مرورگرها (WebRTC، Peer-to-Peer) رد و بدل می‌شود؛ دستگاه (Pi) فقط
  «سیگنالینگ» انجام می‌دهد (چند بستهٔ JSON کوچک). بنابراین هیچ باری روی USB / فلش / CPU نمی‌افتد و
  کاربران دیگر هم‌زمان می‌توانند فایل جابه‌جا کنند، آپلود/دانلود کنند و با دستگاه کار کنند.
* هیچ بخش موجود برنامه تغییر نمی‌کند: مسیرها فقط زیر /api/call/* و /call/* هستند، تنظیمات در یک
  فایل جدا (~/.eleXify/call_settings.json) ذخیره می‌شود و رابط کاربری با after_request به صفحهٔ اصلی
  تزریق می‌شود (در صورت هر خطا، صفحهٔ اصلی دست‌نخورده می‌ماند).
* [v2] کلاینت‌ها هم می‌توانند تماس شروع کنند (چند تماس هم‌زمان). ادمین با سوئیچ «Allow clients to start calls»
  (تنظیمات ← Access یا Call settings) و تیک «Start calls» هر کلاینت (تنظیمات ← Clients) این دسترسی را کنترل می‌کند.
* سیگنالینگ با Long-Poll روی HTTP است (بدون نیاز به WebSocket / پکیج اضافه). فقط Flask لازم است.
* مرورگرها دوربین/میکروفون را فقط در «Secure Context» (HTTPS یا localhost) می‌دهند؛ به همین دلیل
  ماژول به‌صورت اختیاری یک پورت HTTPS (پیش‌فرض 5443، گواهی خودامضا) کنار پورت اصلی بالا می‌آورد.
"""
import os
import json
import time
import threading
import secrets
import subprocess
import hashlib
import base64
import hmac
import ipaddress
import datetime
import tempfile
from collections import deque
from functools import wraps

from flask import request, jsonify, Response, redirect, g as _fg

# ----------------------------------------------------------------------------
# Module state
# ----------------------------------------------------------------------------
_G = {}                       # globals() of the host app (bb1005.py)
_app = None
_cv = threading.Condition()   # one lock + condition for every room/peer mutation
_rooms = {}                   # room id -> _Room  (several calls can run at the same time)
_ended = []                   # recently ended rooms (so late pollers still get "ended")
_watch_n = {}                 # uid -> open /api/call/watch requests (each one holds a server thread for <= 25 s)
MAX_WATCH_PER_USER = 4
_ver = 0                      # bumped whenever the meeting appears / disappears / changes access (wakes /api/call/watch)
_https = {"running": False, "port": 0, "error": "", "ips": [], "started": False, "ca": False}
_cfg_cache = {"mtime": None, "data": None}
_cfg_lock = threading.Lock()

PEER_TIMEOUT = 35.0           # seconds without a poll -> peer is dropped
EMPTY_GRACE = 90.0            # empty meeting is closed after this many seconds
GRAVE_TTL = 30.0              # how long removed peers/rooms stay readable
MAX_ROOMS = 6                 # simultaneous calls on the device (media is P2P, the Pi only relays signalling)
LONE_GRACE = 20.0             # a client-started call ends this long after everybody but one person has left
MAX_BODY = 256 * 1024
QUALITIES = ("low", "medium", "high")
REACTIONS = ("👍", "👏", "❤️", "😂", "😮", "🎉", "🙏", "👋")

CALL_DEFAULTS = {
    "enabled": True,
    "https_enabled": True,
    "https_primary": False,       # True: pages opened over plain http jump to the secure address (needed for notifications)
    "https_port": 5443,
    "max_participants": 6,        # P2P mesh: every extra person multiplies upload; keep it modest on a Pi hotspot
    "default_quality": "auto",    # auto | low | medium | high
    # last-used / default permissions for new meetings (saved automatically when a meeting starts)
    "meeting_defaults": {"lobby": False, "allow_chat": True, "allow_screen": True,
                         "allow_unmute": True, "allow_video": True, "max_quality": "high"},
}


# ----------------------------------------------------------------------------
# Small helpers
# ----------------------------------------------------------------------------
def _gv(name):
    return _G[name]


def _err(msg, code=400):
    return jsonify({"ok": False, "msg": msg}), code


def _clean(v, n):
    s = "".join(ch for ch in str(v or "") if ch >= " " and ch != "\x7f")
    return s.strip()[:n]


def _body():
    b = request.get_json(silent=True)
    return b if isinstance(b, dict) else {}


def _bool(v, default=False):
    if isinstance(v, bool):
        return v
    if v is None:
        return default
    return str(v).lower() in ("1", "true", "yes", "on")


def _log(action, detail="", ident=None):
    try:
        fn = _G.get("log_activity")
        if not fn:
            return
        ip = ""
        try:
            ip = request.remote_addr or ""
        except Exception:
            pass
        fn(action, detail, username=(ident or {}).get("name") or "", ip=ip)
    except Exception:
        pass


# ----------------------------------------------------------------------------
# Call settings (separate file: never touches settings.json)
# ----------------------------------------------------------------------------
def _cfg_file():
    return os.path.join(_gv("SETTINGS_DIR"), "call_settings.json")


def _load_cfg():
    path = _cfg_file()
    try:
        mt = os.path.getmtime(path)
    except OSError:
        mt = None
    with _cfg_lock:
        if _cfg_cache["data"] is not None and _cfg_cache["mtime"] == mt:
            return dict(_cfg_cache["data"])
        d = dict(CALL_DEFAULTS)
        if mt is not None:
            try:
                with open(path, "r", encoding="utf-8") as f:
                    raw = json.load(f)
                if isinstance(raw, dict):
                    d.update({k: raw[k] for k in CALL_DEFAULTS if k in raw})
            except Exception:
                pass
        d["meeting_defaults"] = _clean_md(d.get("meeting_defaults"))
        _cfg_cache["mtime"], _cfg_cache["data"] = mt, d
        return dict(d)


def _clean_md(raw):
    """Validate the default meeting permissions (always returns a complete dict)."""
    base = dict(CALL_DEFAULTS["meeting_defaults"])
    if isinstance(raw, dict):
        for k in ("lobby", "allow_chat", "allow_screen", "allow_unmute", "allow_video"):
            if k in raw:
                base[k] = _bool(raw[k], base[k])
        if raw.get("max_quality") in QUALITIES:
            base["max_quality"] = raw["max_quality"]
    return base


def _save_cfg(d):
    path = _cfg_file()
    os.makedirs(os.path.dirname(path), exist_ok=True)
    fd, tmp = tempfile.mkstemp(dir=os.path.dirname(path), prefix="call_", suffix=".json")
    os.close(fd)
    with open(tmp, "w", encoding="utf-8") as f:
        json.dump(d, f, indent=2, ensure_ascii=False)
    os.replace(tmp, path)
    try:
        os.chmod(path, 0o600)       # may contain TURN credentials
    except Exception:
        pass
    with _cfg_lock:
        _cfg_cache["mtime"], _cfg_cache["data"] = None, None


def _ice_for_clients(cfg, peer):
    """Build temporary TURN REST credentials for this peer."""
    try:
        secret_path = os.path.join(_gv("SETTINGS_DIR"), "turn_shared_secret")
        with open(secret_path, "r", encoding="ascii") as f:
            secret = f.read().strip()

        if len(secret) != 64:
            raise ValueError("Invalid TURN secret length")

        expiry = int(time.time()) + 86400
        username = f"{expiry}:{peer.pid}"
        digest = hmac.new(
            secret.encode("ascii"),
            username.encode("utf-8"),
            hashlib.sha1
        ).digest()
        credential = base64.b64encode(digest).decode("ascii")

        return [
            {"urls": ["stun:bb1005.elexify.ir:3478"]},
            {
                "urls": [
                    "turn:bb1005.elexify.ir:3478?transport=udp",
                    "turn:bb1005.elexify.ir:3478?transport=tcp"
                ],
                "username": username,
                "credential": credential
            }
        ]
    except Exception as e:
        print("[CALL] TURN credentials unavailable:", type(e).__name__)
        return []


# ----------------------------------------------------------------------------
# Identity (re-uses the host app's own login system)
# ----------------------------------------------------------------------------
def _client_may_call(cid):
    """May this client START a call?  Admin-controlled, two levels:
         1) master switch  settings.json -> allow_client_calls   (Settings > Access  /  Call settings)
         2) per-client     client.permissions.allow_call         (Settings > Clients > edit)
       Any error -> False (fail closed)."""
    try:
        if not _gv("load_settings")().get("allow_client_calls", True):
            return False
        c = _gv("get_client_by_id")(cid) or {}
        v = (c.get("permissions") or {}).get("allow_call")
        return True if v is None else bool(v)
    except Exception:
        return False


def _identity():
    cached = getattr(_fg, "_call_ident", False)
    if cached is not False:
        return cached
    ident = None
    try:
        if _gv("is_logged_in")():
            s = _gv("load_settings")()
            ident = {"uid": "admin", "name": _clean(s.get("admin_user") or "admin", 40) or "admin",
                     "role": "admin", "cid": None, "can_start": True}
        else:
            cid = _gv("get_current_client_id")()
            if cid:
                c = _gv("get_client_by_id")(cid)
                if c:
                    ident = {"uid": "c:" + str(cid), "name": _clean(c.get("username") or "member", 40) or "member",
                             "role": "member", "cid": str(cid), "can_start": _client_may_call(cid)}
    except Exception:
        ident = None
    _fg._call_ident = ident
    return ident


# ----------------------------------------------------------------------------
# Room model
# ----------------------------------------------------------------------------
class _Peer(object):
    def __init__(self, ident, ip):
        self.pid = secrets.token_hex(8)
        self.uid = ident["uid"]
        self.name = ident["name"]
        self.role = ident["role"]
        self.cid = ident["cid"]
        self.ip = ip
        self.joined = time.time()
        self.last_seen = self.joined
        self.gone_at = 0.0
        self.mic = self.cam = self.screen = self.hand = False
        self.q = deque(maxlen=800)
        self.seq = 0
        self.chat_ts = deque(maxlen=6)
        self.react_ts = 0.0


class _Room(object):
    def __init__(self, ident, title, invited, o):
        self.id = secrets.token_hex(6)
        self.title = title
        self.host_uid = ident["uid"]
        self.host_name = ident["name"]
        self.admin_host = ident["role"] == "admin"
        self.had_multi = False                      # at least two people were in the call at some point
        self.lone_since = None
        self.created = time.time()
        self.invited = invited                      # None = every member, else set(cid)
        self.lobby = o["lobby"]
        self.locked = False
        self.allow_chat = o["allow_chat"]
        self.allow_screen = o["allow_screen"]
        self.allow_unmute = o["allow_unmute"]
        self.allow_video = o["allow_video"]
        self.max_quality = o["max_quality"]
        self.max_peers = o["max_peers"]
        self.spotlight = None
        self.peers = {}
        self.waiting = {}
        self.grave = {}
        self.chat = deque(maxlen=150)
        self.ended = False
        self.ended_at = 0.0
        self.empty_since = time.time()


def _room_pub(r):
    return {
        "id": r.id, "title": r.title, "host": r.host_name, "host_uid": r.host_uid, "locked": r.locked, "lobby": r.lobby,
        "allow_chat": r.allow_chat, "allow_screen": r.allow_screen,
        "allow_unmute": r.allow_unmute, "allow_video": r.allow_video,
        "max_quality": r.max_quality, "spotlight": r.spotlight, "started": r.created,
        "count": len(r.peers), "waiting": len(r.waiting),
    }


def _roster(r):
    return [{"pid": p.pid, "name": p.name, "role": p.role, "mic": p.mic, "cam": p.cam,
             "screen": p.screen, "hand": p.hand, "joined": p.joined, "host": p.uid == r.host_uid}
            for p in sorted(r.peers.values(), key=lambda x: x.joined)]


def _waiting_list(r):
    return [{"pid": p.pid, "name": p.name, "since": p.joined}
            for p in sorted(r.waiting.values(), key=lambda x: x.joined)]


def _is_mod(r, p):
    """Moderator = the device admin (everywhere) or the person who started this call."""
    return p.role == "admin" or p.uid == r.host_uid


def _in_room(r, uid):
    return any(p.uid == uid for p in list(r.peers.values()) + list(r.waiting.values()))


def _visible(r, ident):
    """A call is shown only to people who may join it (admin sees all) - other clients' private calls stay hidden."""
    if r.ended:
        return False
    if ident["role"] == "admin" or r.host_uid == ident["uid"] or _in_room(r, ident["uid"]):
        return True
    return r.invited is None or ident["cid"] in r.invited


def _visible_rooms(ident):
    return sorted([r for r in _rooms.values() if _visible(r, ident)], key=lambda x: -x.created)


def _pick_from(vis, ident):
    """The call to show in the launcher: the one I am in, else the one I host, else the newest."""
    for r in vis:
        if _in_room(r, ident["uid"]):
            return r
    for r in vis:
        if r.host_uid == ident["uid"]:
            return r
    return vis[0] if vis else None


def _pick_room(ident):
    return _pick_from(_visible_rooms(ident), ident)


# NOTE: every function below whose name starts with "_" and mutates rooms must be called with _cv held.
def _bump():
    """Wake every idle page that is long-polling /api/call/watch. Call with _cv held."""
    global _ver
    _ver += 1
    _cv.notify_all()


def _push(p, ev):
    p.seq += 1
    ev["seq"] = p.seq
    p.q.append(ev)
    _cv.notify_all()


def _push_all(r, ev, exclude=None):
    for p in list(r.peers.values()):
        if p is not exclude:
            _push(p, dict(ev))


def _push_roster(r):
    base = {"t": "roster", "list": _roster(r), "room": _room_pub(r)}
    for p in list(r.peers.values()):
        ev = dict(base)
        if _is_mod(r, p):
            ev["waiting_list"] = _waiting_list(r)
        _push(p, ev)


def _drop_peer(r, p, event=None):
    r.peers.pop(p.pid, None)
    r.waiting.pop(p.pid, None)
    if event:
        _push(p, event)
    p.gone_at = time.time()
    r.grave[p.pid] = p
    if r.spotlight == p.pid:
        r.spotlight = None
    _push_roster(r)


def _end_room(r, reason):
    if r.ended:
        return
    r.ended = True
    r.ended_at = time.time()
    for p in list(r.peers.values()) + list(r.waiting.values()):
        _push(p, {"t": "ended", "reason": reason})
        p.gone_at = time.time()
        r.grave[p.pid] = p
    r.peers.clear()
    r.waiting.clear()
    _rooms.pop(r.id, None)
    _ended.append(r)
    _bump()


def _find(pid):
    rooms = list(_rooms.values()) + list(_ended)
    for r in rooms:
        if pid in r.peers:
            return r, r.peers[pid], "peers"
        if pid in r.waiting:
            return r, r.waiting[pid], "waiting"
        if pid in r.grave:
            return r, r.grave[pid], "grave"
    return None, None, None


def _can_join(r, ident):
    if ident["role"] == "admin" or ident["uid"] == r.host_uid:
        return True, ""
    if r.invited is not None and ident["cid"] not in r.invited:
        return False, "not_invited"
    already = any(p.uid == ident["uid"] for p in list(r.peers.values()) + list(r.waiting.values()))
    if r.locked and not already:
        return False, "locked"
    if len(r.peers) >= r.max_peers and not already:
        return False, "full"
    return True, ""


def _join_payload(r, p, cfg):
    d = {"ok": True, "pid": p.pid, "me": {"uid": p.uid, "name": p.name, "role": p.role},
         "room": _room_pub(r), "roster": _roster(r), "chat": list(r.chat),
         "ice": _ice_for_clients(cfg, p)}
    if _is_mod(r, p):
        d["waiting_list"] = _waiting_list(r)
    return d


def _admit(r, p, cfg):
    r.waiting.pop(p.pid, None)
    r.peers[p.pid] = p
    p.last_seen = time.time()
    ev = _join_payload(r, p, cfg)
    ev["t"] = "admitted"
    _push(p, ev)
    _push_roster(r)


# ----------------------------------------------------------------------------
# Background reaper
# ----------------------------------------------------------------------------
def _reaper():
    while True:
        time.sleep(4.0)
        try:
            now = time.time()
            with _cv:
                for r in list(_rooms.values()):
                    for coll in (r.peers, r.waiting):
                        for p in list(coll.values()):
                            if now - p.last_seen > PEER_TIMEOUT:
                                _drop_peer(r, p)
                    if r.peers:
                        r.empty_since = None
                        if len(r.peers) >= 2:
                            r.had_multi = True
                            r.lone_since = None
                        elif r.had_multi and not r.admin_host:
                            # a client-started call: when only one person is left it is over
                            if r.lone_since is None:
                                r.lone_since = now
                            elif now - r.lone_since > LONE_GRACE:
                                _end_room(r, "alone")
                                continue
                    else:
                        if r.empty_since is None:
                            r.empty_since = now
                        elif now - r.empty_since > EMPTY_GRACE:
                            _end_room(r, "empty")
                            continue
                    for pid, p in list(r.grave.items()):
                        if now - p.gone_at > GRAVE_TTL:
                            r.grave.pop(pid, None)
                _ended[:] = [x for x in _ended if now - x.ended_at < GRAVE_TTL]
        except Exception as e:     # never let the reaper die
            print("[CALL] reaper error:", e)


# ----------------------------------------------------------------------------
# HTTPS listener (self-signed) — required for camera/mic on http://IP:port
# ----------------------------------------------------------------------------
def _local_ips():
    ips = {"127.0.0.1", "10.42.0.1", "192.168.4.1"}   # NetworkManager hotspot / common AP gateways
    try:
        out = subprocess.run(["hostname", "-I"], stdout=subprocess.PIPE, stderr=subprocess.DEVNULL,
                             text=True, timeout=3).stdout
        ips.update(out.split())
    except Exception:
        pass
    good = []
    for i in ips:
        try:
            ipaddress.ip_address(i)
            good.append(i)
        except ValueError:
            pass
    return sorted(good)


# The local CA is only allowed to vouch for these names/addresses (X.509 Name Constraints). Even if ca.key were
# ever stolen, a device that trusts this CA still could not be fooled about google.com, a bank, etc.
_CA_VERSION = 2
_PRIV_NETS = ["10.0.0.0/8", "172.16.0.0/12", "192.168.0.0/16", "169.254.0.0/16", "127.0.0.0/8",
              "::1/128", "fc00::/7", "fe80::/10"]
_CA_DNS = ["localhost", "elexify.local"]


def _ip_permitted(i):
    try:
        ip = ipaddress.ip_address(i)
        return any(ip in ipaddress.ip_network(n) for n in _PRIV_NETS)
    except ValueError:
        return False


def _ca_version(d):
    try:
        with open(os.path.join(d, "ca.json"), "r", encoding="utf-8") as f:
            return int(json.load(f).get("v", 0))
    except Exception:
        return 0


def _gen_cert(crt, key, ips):
    """Create (once) a local root CA and a server certificate signed by it.

    Why: Chrome refuses to register a Service Worker on a page whose certificate is not trusted, even
    after "proceed anyway", and notifications in the background need that Service Worker. If ca.crt is
    installed once on a phone/PC, https://<device-ip>:<port> becomes fully trusted. If the CA is never
    installed everything still works exactly as before (call + in-tab notifications)."""
    d = os.path.dirname(crt)
    ca_crt, ca_key = os.path.join(d, "ca.crt"), os.path.join(d, "ca.key")
    san_names = list(_CA_DNS)
    ips = [i for i in ips if _ip_permitted(i)]      # an address outside the constraints would make the leaf invalid
    new_ca = not (os.path.exists(ca_crt) and os.path.exists(ca_key) and _ca_version(d) >= _CA_VERSION)
    try:
        from cryptography import x509
        from cryptography.x509.oid import NameOID, ExtendedKeyUsageOID
        from cryptography.hazmat.primitives import hashes, serialization
        from cryptography.hazmat.primitives.asymmetric import ec
        now = datetime.datetime.now(datetime.timezone.utc)

        def _write_key(path, k):
            fd = os.open(path, os.O_WRONLY | os.O_CREAT | os.O_TRUNC, 0o600)
            with os.fdopen(fd, "wb") as f:
                f.write(k.private_bytes(serialization.Encoding.PEM, serialization.PrivateFormat.TraditionalOpenSSL,
                                        serialization.NoEncryption()))

        if not new_ca:
            with open(ca_crt, "rb") as f:
                ca = x509.load_pem_x509_certificate(f.read())
            with open(ca_key, "rb") as f:
                cak = serialization.load_pem_private_key(f.read(), password=None)
        else:
            cak = ec.generate_private_key(ec.SECP256R1())
            cname = x509.Name([x509.NameAttribute(NameOID.COMMON_NAME, u"eleXify Byte Box Local CA")])
            ca = (x509.CertificateBuilder()
                  .subject_name(cname).issuer_name(cname).public_key(cak.public_key())
                  .serial_number(x509.random_serial_number())
                  .not_valid_before(now - datetime.timedelta(days=1))
                  .not_valid_after(now + datetime.timedelta(days=3650))
                  .add_extension(x509.BasicConstraints(ca=True, path_length=0), critical=True)
                  .add_extension(x509.KeyUsage(digital_signature=True, content_commitment=False, key_encipherment=False,
                                               data_encipherment=False, key_agreement=False, key_cert_sign=True,
                                               crl_sign=True, encipher_only=False, decipher_only=False), critical=True)
                  .add_extension(x509.NameConstraints(
                      permitted_subtrees=[x509.DNSName(n) for n in _CA_DNS] +
                                         [x509.IPAddress(ipaddress.ip_network(n)) for n in _PRIV_NETS],
                      excluded_subtrees=None), critical=True)
                  .add_extension(x509.SubjectKeyIdentifier.from_public_key(cak.public_key()), critical=False)
                  .sign(cak, hashes.SHA256()))
            _write_key(ca_key, cak)
            with open(ca_crt, "wb") as f:
                f.write(ca.public_bytes(serialization.Encoding.PEM))
            with open(os.path.join(d, "ca.json"), "w", encoding="utf-8") as f:
                json.dump({"v": _CA_VERSION}, f)

        k = ec.generate_private_key(ec.SECP256R1())
        name = x509.Name([x509.NameAttribute(NameOID.COMMON_NAME, u"eleXify Byte Box")])
        san = [x509.DNSName(n) for n in san_names] + [x509.IPAddress(ipaddress.ip_address(i)) for i in ips]
        cert = (x509.CertificateBuilder()
                .subject_name(name).issuer_name(ca.subject).public_key(k.public_key())
                .serial_number(x509.random_serial_number())
                .not_valid_before(now - datetime.timedelta(days=1))
                .not_valid_after(now + datetime.timedelta(days=800))      # iOS rejects > 825 days
                .add_extension(x509.SubjectAlternativeName(san), critical=False)
                .add_extension(x509.BasicConstraints(ca=False, path_length=None), critical=True)
                .add_extension(x509.KeyUsage(digital_signature=True, content_commitment=False, key_encipherment=False,
                                             data_encipherment=False, key_agreement=False, key_cert_sign=False,
                                             crl_sign=False, encipher_only=False, decipher_only=False), critical=True)
                .add_extension(x509.ExtendedKeyUsage([ExtendedKeyUsageOID.SERVER_AUTH]), critical=False)
                .add_extension(x509.AuthorityKeyIdentifier.from_issuer_public_key(cak.public_key()), critical=False)
                .add_extension(x509.SubjectKeyIdentifier.from_public_key(k.public_key()), critical=False)
                .sign(cak, hashes.SHA256()))
        _write_key(key, k)
        with open(crt, "wb") as f:
            f.write(cert.public_bytes(serialization.Encoding.PEM))
        return
    except ImportError:
        pass

    # ---- fallback without the "cryptography" package: same thing with the openssl binary ----
    def run(*a):
        subprocess.run(list(a), check=True, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, timeout=120)

    san = "subjectAltName=" + ",".join(["DNS:" + n for n in san_names] + ["IP:" + i for i in ips])
    if new_ca:
        nc = "nameConstraints=critical," + ",".join(
            ["permitted;DNS:" + n for n in _CA_DNS] +
            ["permitted;IP:%s/%s" % (ipaddress.ip_network(n).network_address, ipaddress.ip_network(n).netmask) for n in _PRIV_NETS])
        run("openssl", "req", "-x509", "-newkey", "ec", "-pkeyopt", "ec_paramgen_curve:prime256v1", "-nodes",
            "-keyout", ca_key, "-out", ca_crt, "-days", "3650", "-subj", "/CN=eleXify Byte Box Local CA",
            "-addext", "basicConstraints=critical,CA:TRUE,pathlen:0", "-addext", "keyUsage=critical,keyCertSign,cRLSign",
            "-addext", nc)
        with open(os.path.join(d, "ca.json"), "w", encoding="utf-8") as f:
            json.dump({"v": _CA_VERSION}, f)
    csr, ext = os.path.join(d, "call.csr"), os.path.join(d, "call_ext.cnf")
    try:
        run("openssl", "req", "-new", "-newkey", "ec", "-pkeyopt", "ec_paramgen_curve:prime256v1", "-nodes",
            "-keyout", key, "-out", csr, "-subj", "/CN=eleXify Byte Box")
        with open(ext, "w", encoding="utf-8") as f:
            f.write(san + "\nbasicConstraints=critical,CA:FALSE\nkeyUsage=critical,digitalSignature\nextendedKeyUsage=serverAuth\n")
        run("openssl", "x509", "-req", "-in", csr, "-CA", ca_crt, "-CAkey", ca_key, "-CAcreateserial",
            "-out", crt, "-days", "800", "-sha256", "-extfile", ext)
    finally:
        for p in (csr, ext):
            try:
                os.remove(p)
            except Exception:
                pass
    for p in (key, ca_key):
        try:
            os.chmod(p, 0o600)
        except Exception:
            pass


def _ensure_cert():
    d = os.path.join(_gv("SETTINGS_DIR"), "call_tls")
    os.makedirs(d, exist_ok=True)
    try:
        os.chmod(d, 0o700)               # holds the private keys
    except Exception:
        pass
    crt, key, meta = (os.path.join(d, n) for n in ("call.crt", "call.key", "call.json"))
    ca_crt = os.path.join(d, "ca.crt")
    old = []
    try:
        with open(meta, "r", encoding="utf-8") as f:
            old = json.load(f).get("ips", [])
    except Exception:
        pass
    # Union of every IP ever seen: the certificate (and the browser's "proceed anyway" decision)
    # only changes when a brand-new address shows up.
    ips = sorted(set(old) | set(_local_ips()))
    # an old self-signed certificate (no ca.crt yet) is replaced once by a CA-signed one
    fresh = (os.path.exists(crt) and os.path.exists(key) and os.path.exists(ca_crt) and _ca_version(d) >= _CA_VERSION and ips == sorted(old)
             and time.time() - os.path.getmtime(crt) < 700 * 86400)
    if not fresh:
        _gen_cert(crt, key, ips)
        with open(meta, "w", encoding="utf-8") as f:
            json.dump({"ips": ips}, f)
    _https["ips"] = ips
    _https["ca"] = os.path.exists(ca_crt)
    return crt, key


def _start_https():
    cfg = _load_cfg()
    if not cfg.get("https_enabled") or _https["started"]:
        return
    _https["started"] = True
    port = int(cfg.get("https_port") or 5443)

    def run():
        try:
            time.sleep(2.0)                      # keep boot fast; the main server comes first
            crt, key = _ensure_cert()
            from werkzeug.serving import make_server
            srv = make_server("0.0.0.0", port, _app, threaded=True, ssl_context=(crt, key))
            _https.update(running=True, port=port, error="")
            print("[CALL] HTTPS listener ready on port %d (local CA certificate)" % port)

            def _watch_ips():
                # hotspot <-> Wi-Fi switch / DHCP renewal: a new address must be added to the certificate,
                # otherwise the browser shows a name-mismatch error until the next restart
                while True:
                    time.sleep(30)
                    try:
                        if not set(_local_ips()) <= set(_https["ips"]):
                            c2, k2 = _ensure_cert()
                            ctx = getattr(srv, "ssl_context", None)
                            if ctx is not None:
                                ctx.load_cert_chain(c2, k2)          # new connections use the new certificate
                            print("[CALL] certificate re-issued for new address(es):", _https["ips"])
                    except Exception as e:
                        print("[CALL] certificate refresh failed:", e)

            threading.Thread(target=_watch_ips, daemon=True).start()
            srv.serve_forever()
        except Exception as e:
            _https.update(running=False, port=0, error=str(e), started=False)
            print("[CALL] HTTPS listener failed:", e)

    threading.Thread(target=run, daemon=True).start()


# ----------------------------------------------------------------------------
# Status payload (shared by /status and /watch)
# ----------------------------------------------------------------------------
def _status_payload(ident, cfg):
    out = {"ok": True, "enabled": bool(cfg["enabled"]), "me": ident, "room": None, "rooms": [],
           "can_start": bool(ident.get("can_start")),
           "https": {"running": _https["running"], "port": _https["port"],
                     "primary": bool(cfg.get("https_primary")), "ca": bool(_https.get("ca"))},
           "defaults": {"quality": cfg["default_quality"], "meeting": cfg["meeting_defaults"]}}
    if not cfg["enabled"]:
        return out
    with _cv:
        vis = _visible_rooms(ident)
        picked = _pick_from(vis, ident)
        for r in vis[:12]:
            can, why = _can_join(r, ident)
            pub = _room_pub(r)
            pub.update(can_join=can, reason=why, in_room=_in_room(r, ident["uid"]))
            out["rooms"].append(pub)
            if r is picked:
                out["room"] = pub
    return out


# ----------------------------------------------------------------------------
# Route installation
# ----------------------------------------------------------------------------
def _install(app):
    def route(rule, methods=("GET",), admin=False, always=False):
        def deco(fn):
            @wraps(fn)
            def wrapper(*a, **k):
                ident = _identity()
                if ident is None:
                    return _err("Unauthorized", 401)
                cfg = _load_cfg()
                if not cfg["enabled"] and not always:
                    return _err("Video calls are disabled", 403)
                if admin and ident["role"] != "admin":
                    return _err("Admin only", 403)
                return fn(ident, cfg, *a, **k)
            app.add_url_rule(rule, endpoint="call_" + fn.__name__, view_func=wrapper, methods=list(methods))
            return wrapper
        return deco

    # ---- tiny CSRF + size guard for our POST endpoints --------------------------------
    @app.before_request
    def _call_guard():
        if request.path.startswith("/api/call/") and request.method == "POST":
            if request.headers.get("X-Requested-With") != "elexify-call":
                return _err("Bad request", 400)
            if (request.content_length or 0) > MAX_BODY:
                return _err("Too large", 413)
        return None

    # ---- status: cheap, polled by every open page --------------------------------------
    @route("/api/call/status", always=True)
    def status(ident, cfg):
        return jsonify(_status_payload(ident, cfg))

    # ---- watch: long-poll that returns the moment a meeting starts / ends -----------------
    # No timers are involved on the browser side (fetch -> await -> fetch), so background tabs are
    # not throttled and the invitation arrives instantly, even offline (no push server needed).
    @route("/api/call/watch", always=True)
    def watch(ident, cfg):
        try:
            since = int(request.args.get("v", "-1"))
            wait = min(25.0, max(0.0, float(request.args.get("wait", "25"))))
        except ValueError:
            since, wait = -1, 25.0
        deadline = time.time() + wait
        uid = ident["uid"]
        with _cv:
            if _watch_n.get(uid, 0) >= MAX_WATCH_PER_USER:      # one account cannot pin every server thread
                return _err("too_many", 429)
            _watch_n[uid] = _watch_n.get(uid, 0) + 1
        try:
            with _cv:
                while _ver == since:
                    rem = deadline - time.time()
                    if rem <= 0:
                        break
                    _cv.wait(min(rem, 5.0))
                ver = _ver
        finally:
            with _cv:
                n = _watch_n.get(uid, 1) - 1
                if n > 0:
                    _watch_n[uid] = n
                else:
                    _watch_n.pop(uid, None)
        out = _status_payload(ident, cfg)
        out["ver"] = ver
        return jsonify(out)

    @route("/api/call/members")
    def members(ident, cfg):
        if ident["role"] != "admin" and not ident.get("can_start"):
            return _err("call_not_allowed", 403)
        auth = _gv("get_client_auth")() or {}
        me = str(ident.get("cid") or "")
        lst = [{"cid": str(cid), "username": str(d.get("username", ""))}
               for cid, d in auth.items() if isinstance(d, dict) and str(cid) != me]
        lst.sort(key=lambda x: x["username"].lower())
        return jsonify(ok=True, members=lst)

    @route("/api/call/start", ("POST",))
    def start(ident, cfg):
        # The device admin may always start a call; a client only when the admin allowed it
        # (Settings > Access "Allow clients to start calls" + the per-client "Start calls" box).
        if ident["role"] != "admin" and not ident.get("can_start"):
            return _err("call_not_allowed", 403)
        b = _body()
        title = _clean(b.get("title"), 80) or "Meeting"
        inv = b.get("invite", "all")
        invited = None
        if inv != "all":
            auth = _gv("get_client_auth")() or {}
            invited = set(str(c) for c in (inv if isinstance(inv, list) else []) if str(c) in auth)
            if ident["cid"]:
                invited.discard(str(ident["cid"]))
            if not invited:
                return _err("Select at least one member", 400)
            if ident["cid"]:
                invited.add(str(ident["cid"]))          # the caller can always (re)join their own call
        md = _clean_md(cfg["meeting_defaults"])        # permissions live ONLY in Call settings
        o = dict(md)
        o["max_peers"] = max(2, min(16, int(cfg.get("max_participants") or 6)))
        with _cv:
            live = [x for x in _rooms.values() if not x.ended]
            mine = next((x for x in live if x.host_uid == ident["uid"]), None)
            if mine:
                return jsonify(ok=False, msg="A meeting is already running", room=_room_pub(mine)), 409
            if any(_in_room(x, ident["uid"]) for x in live):
                return _err("You are already in a call", 409)
            if len(live) >= MAX_ROOMS:
                return _err("Too many calls are running", 429)
            r = _Room(ident, title, invited, o)
            _rooms[r.id] = r
            _bump()
            pub = _room_pub(r)
        _log("Video call started", title, ident)
        return jsonify(ok=True, room=pub)

    @route("/api/call/end", ("POST",))
    def end(ident, cfg):
        rid = str(_body().get("room", "") or "")
        with _cv:
            if rid:
                r = _rooms.get(rid)
            else:
                r = next((x for x in _rooms.values() if not x.ended and x.host_uid == ident["uid"]), None)
            if r and not r.ended:
                if ident["role"] != "admin" and r.host_uid != ident["uid"]:
                    return _err("Not allowed", 403)
                _end_room(r, "host")
                title = r.title
            else:
                title = ""
        if title:
            _log("Video call ended", title, ident)
        return jsonify(ok=True)

    @route("/api/call/join", ("POST",))
    def join(ident, cfg):
        rid = str(_body().get("room", "") or "")
        with _cv:
            r = _rooms.get(rid) if rid else _pick_room(ident)
            if not r or r.ended:
                return _err("no_meeting", 404)
            if not _visible(r, ident):
                return _err("not_invited", 403)
            can, why = _can_join(r, ident)
            if not can:
                return _err(why, 403 if why == "not_invited" else (423 if why == "locked" else 409))
            # one live session per account: a second tab/device (or another call) replaces the first
            for rr in list(_rooms.values()):
                for coll in (rr.peers, rr.waiting):
                    for old in list(coll.values()):
                        if old.uid == ident["uid"]:
                            _drop_peer(rr, old, {"t": "replaced"})
            p = _Peer(ident, request.remote_addr or "")
            if ident["role"] != "admin" and ident["uid"] != r.host_uid and r.lobby:
                r.waiting[p.pid] = p
                _push_roster(r)          # tell the host somebody is waiting
                return jsonify(ok=True, waiting=True, pid=p.pid, me={"uid": p.uid, "name": p.name, "role": p.role},
                               room={"id": r.id, "title": r.title, "host": r.host_name, "host_uid": r.host_uid})
            r.peers[p.pid] = p
            r.empty_since = None
            _push_roster(r)
            payload = _join_payload(r, p, cfg)
        _log("Joined video call", r.title, ident)
        return jsonify(payload)

    @route("/api/call/leave", ("POST",))
    def leave(ident, cfg):
        pid = str(_body().get("pid", ""))
        with _cv:
            r, p, where = _find(pid)
            if p and p.uid == ident["uid"] and where in ("peers", "waiting"):
                _drop_peer(r, p)
        return jsonify(ok=True)

    @route("/api/call/events")
    def events(ident, cfg):
        pid = request.args.get("pid", "")
        try:
            since = int(request.args.get("since", "0"))
            wait = min(25.0, max(0.0, float(request.args.get("wait", "20"))))
        except ValueError:
            since, wait = 0, 20.0
        deadline = time.time() + wait
        with _cv:
            while True:
                r, p, where = _find(pid)
                if not p or p.uid != ident["uid"]:
                    return _err("gone", 410)
                if where != "grave":
                    p.last_seen = time.time()
                while p.q and p.q[0]["seq"] <= since:
                    p.q.popleft()
                if p.q or where == "grave":
                    return jsonify(ok=True, events=list(p.q), seq=p.seq, state=where)
                rem = deadline - time.time()
                if rem <= 0:
                    return jsonify(ok=True, events=[], seq=p.seq, state=where)
                _cv.wait(min(rem, 5.0))

    @route("/api/call/signal", ("POST",))
    def signal(ident, cfg):
        b = _body()
        msgs = b.get("msgs")
        if not isinstance(msgs, list) or len(msgs) > 64:
            return _err("bad request", 400)
        sent = 0
        with _cv:
            r, p, where = _find(str(b.get("pid", "")))
            if not p or p.uid != ident["uid"] or where != "peers":
                return _err("gone", 410)
            p.last_seen = time.time()
            for m in msgs:
                if not isinstance(m, dict) or not isinstance(m.get("data"), dict):
                    continue
                target = r.peers.get(str(m.get("to", "")))
                if not target or target is p:
                    continue
                if len(json.dumps(m["data"], separators=(",", ":"))) > 48000:
                    continue
                _push(target, {"t": "signal", "from": p.pid, "data": m["data"]})
                sent += 1
        return jsonify(ok=True, sent=sent)

    @route("/api/call/state", ("POST",))
    def state(ident, cfg):
        b = _body()
        rejected = []
        with _cv:
            r, p, where = _find(str(b.get("pid", "")))
            if not p or p.uid != ident["uid"] or where != "peers":
                return _err("gone", 410)
            p.last_seen = time.time()
            is_admin = _is_mod(r, p)          # host (admin or the client who started the call) is never restricted
            if "mic" in b:
                v = _bool(b["mic"])
                if v and not is_admin and not r.allow_unmute:
                    v = False
                    rejected.append("mic")
                p.mic = v
            if "cam" in b:
                v = _bool(b["cam"])
                if v and not is_admin and not r.allow_video:
                    v = False
                    rejected.append("cam")
                p.cam = v
            if "screen" in b:
                v = _bool(b["screen"])
                if v and not is_admin and not r.allow_screen:
                    v = False
                    rejected.append("screen")
                p.screen = v
            if "hand" in b:
                p.hand = _bool(b["hand"])
            _push_roster(r)
            st = {"mic": p.mic, "cam": p.cam, "screen": p.screen, "hand": p.hand}
        return jsonify(ok=True, rejected=rejected, state=st)

    @route("/api/call/chat", ("POST",))
    def chat(ident, cfg):
        b = _body()
        text = str(b.get("text") or "").replace("\r", "").strip()[:1000]
        if not text:
            return _err("empty", 400)
        with _cv:
            r, p, where = _find(str(b.get("pid", "")))
            if not p or p.uid != ident["uid"] or where != "peers":
                return _err("gone", 410)
            if not _is_mod(r, p) and not r.allow_chat:
                return _err("chat_disabled", 403)
            now = time.time()
            if len(p.chat_ts) == p.chat_ts.maxlen and now - p.chat_ts[0] < 4.0:
                return _err("slow_down", 429)
            p.chat_ts.append(now)
            msg = {"t": "chat", "id": secrets.token_hex(4), "from": p.pid, "name": p.name,
                   "role": p.role, "text": text, "ts": now}
            r.chat.append(msg)
            _push_all(r, msg)
        return jsonify(ok=True)

    @route("/api/call/react", ("POST",))
    def react(ident, cfg):
        b = _body()
        emoji = str(b.get("emoji", ""))
        if emoji not in REACTIONS:
            return _err("bad emoji", 400)
        with _cv:
            r, p, where = _find(str(b.get("pid", "")))
            if not p or p.uid != ident["uid"] or where != "peers":
                return _err("gone", 410)
            now = time.time()
            if now - p.react_ts < 0.6:
                return jsonify(ok=True)
            p.react_ts = now
            _push_all(r, {"t": "react", "from": p.pid, "emoji": emoji})
        return jsonify(ok=True)

    # ---- host (admin) moderation ---------------------------------------------------------
    @route("/api/call/host", ("POST",))
    def host(ident, cfg):
        b = _body()
        act = str(b.get("action", ""))
        tid = str(b.get("target", "") or "")
        with _cv:
            r, me, where = _find(str(b.get("pid", "")))
            if not me or where != "peers" or not _is_mod(r, me) or me.uid != ident["uid"] or r.ended:
                return _err("gone", 410)
            tgt = r.peers.get(tid) if tid else None
            wtgt = r.waiting.get(tid) if tid else None
            members_in = [p for p in r.peers.values() if not _is_mod(r, p)]
            if (tgt and tgt.role == "admin" and me.role != "admin") or (wtgt and wtgt.role == "admin" and me.role != "admin"):
                return _err("Not allowed", 403)         # a client host can never moderate the device admin

            if act == "end":
                _end_room(r, "host")
                _log("Video call ended", r.title, ident)
                return jsonify(ok=True)
            elif act == "mute" and tgt:
                tgt.mic = False
                _push(tgt, {"t": "force", "what": "mic"})
            elif act == "mute_all":
                for p in members_in:
                    p.mic = False
                    _push(p, {"t": "force", "what": "mic"})
                if _bool(b.get("lock_unmute")):
                    r.allow_unmute = False
            elif act == "cam_off" and tgt:
                tgt.cam = False
                _push(tgt, {"t": "force", "what": "cam"})
            elif act == "stop_share" and tgt:
                tgt.screen = False
                _push(tgt, {"t": "force", "what": "screen"})
            elif act == "ask" and tgt:
                what = "cam" if b.get("what") == "cam" else "mic"
                _push(tgt, {"t": "ask", "what": what, "from": me.name})
            elif act == "lower_hand" and tgt:
                tgt.hand = False
                _push(tgt, {"t": "force", "what": "hand"})
            elif act == "kick" and tgt and tgt.role != "admin" and tgt.uid != r.host_uid:
                _drop_peer(r, tgt, {"t": "kicked"})
                return jsonify(ok=True)
            elif act == "admit" and wtgt:
                _admit(r, wtgt, cfg)
                return jsonify(ok=True)
            elif act == "admit_all":
                for p in list(r.waiting.values()):
                    _admit(r, p, cfg)
                return jsonify(ok=True)
            elif act == "deny" and wtgt:
                _drop_peer(r, wtgt, {"t": "denied"})
                return jsonify(ok=True)
            elif act == "spotlight":
                r.spotlight = tgt.pid if tgt else None
            elif act == "options":
                o = b.get("options") if isinstance(b.get("options"), dict) else {}
                _bump()
                for k in ("lobby", "locked", "allow_chat", "allow_screen", "allow_unmute", "allow_video"):
                    if k in o:
                        setattr(r, k, _bool(o[k]))
                if o.get("max_quality") in QUALITIES:
                    r.max_quality = o["max_quality"]
                if not r.allow_screen:
                    for p in members_in:
                        if p.screen:
                            p.screen = False
                            _push(p, {"t": "force", "what": "screen"})
                if not r.allow_video:
                    for p in members_in:
                        if p.cam:
                            p.cam = False
                            _push(p, {"t": "force", "what": "cam"})
            else:
                return _err("bad action", 400)
            _push_roster(r)
        return jsonify(ok=True)

    # ---- admin-only call settings ----------------------------------------------------------
    @route("/api/call/settings", ("GET", "POST"), admin=True, always=True)
    def settings(ident, cfg):
        if request.method == "GET":
            client_calls = bool(_gv("load_settings")().get("allow_client_calls", True))
            return jsonify(ok=True, settings=cfg, https=dict(_https), client_calls=client_calls)
        b = _body()
        new = dict(cfg)
        if "enabled" in b:
            new["enabled"] = _bool(b["enabled"])
        if "https_enabled" in b:
            new["https_enabled"] = _bool(b["https_enabled"])
        if "https_primary" in b:
            new["https_primary"] = _bool(b["https_primary"])
        try:
            if "https_port" in b:
                p = int(b["https_port"])
                if not (p == 443 or 1024 <= p <= 65535) or p == int(_gv("WEB_PORT") if "WEB_PORT" in _G else 5000):
                    return _err("Invalid HTTPS port", 400)
                new["https_port"] = p
            if "max_participants" in b:
                new["max_participants"] = max(2, min(16, int(b["max_participants"])))
        except (TypeError, ValueError):
            return _err("Invalid number", 400)
        if b.get("default_quality") in ("auto",) + QUALITIES:
            new["default_quality"] = b["default_quality"]
        if "meeting_defaults" in b:
            new["meeting_defaults"] = _clean_md(b["meeting_defaults"])
        _save_cfg(new)
        if "allow_client_calls" in b:                    # master switch lives in the app's own settings.json
            hs = _gv("load_settings")()
            hs["allow_client_calls"] = _bool(b["allow_client_calls"])
            _gv("save_settings")(hs)
        with _cv:
            _bump()                      # enabled / disabled -> idle pages learn about it at once
        restart = (new["https_port"] != cfg["https_port"]) or (cfg["https_enabled"] and not new["https_enabled"])
        if new["https_enabled"]:
            _start_https()
        if not new["enabled"]:
            with _cv:
                for r in list(_rooms.values()):
                    _end_room(r, "disabled")
        return jsonify(ok=True, settings=new, https=dict(_https), restart_needed=bool(restart))

    # ---- static assets + entry points ---------------------------------------------------------
    @app.route("/call/widget.js")
    def call_widget_js():
        return _asset(WIDGET_JS, "application/javascript; charset=utf-8")

    @app.route("/call/widget.css")
    def call_widget_css():
        return _asset(WIDGET_CSS, "text/css; charset=utf-8")

    @app.route("/call/sw.js")
    def call_sw_js():
        resp = Response(SW_JS, mimetype="application/javascript")
        resp.headers["Content-Type"] = "application/javascript; charset=utf-8"
        resp.headers["Service-Worker-Allowed"] = "/"          # lets it control the whole origin
        resp.headers["Cache-Control"] = "no-cache"
        return resp

    @app.route("/call/ca.crt")
    def call_ca_crt():
        if _identity() is None:
            return _err("Unauthorized", 401)
        p = os.path.join(_gv("SETTINGS_DIR"), "call_tls", "ca.crt")
        if not os.path.exists(p):
            return _err("Certificate not created yet (HTTPS listener is starting)", 404)
        with open(p, "rb") as f:
            data = f.read()
        resp = Response(data, mimetype="application/x-x509-ca-cert")
        resp.headers["Content-Disposition"] = 'attachment; filename="eleXify-ByteBox-CA.crt"'
        resp.headers["Cache-Control"] = "no-cache"
        return resp

    @app.route("/call")
    def call_entry():
        return redirect("/?call=1")

    # ---- inject the launcher into the main page (and nothing else) ------------------------------
    @app.after_request
    def _call_inject(resp):
        try:
            if request.path != "/" or request.method != "GET" or resp.status_code != 200:
                return resp
            if resp.mimetype != "text/html" or resp.direct_passthrough:
                return resp
            ident = _identity()
            if ident is None:
                return resp
            # disabled: members get nothing, but the admin keeps the icon so Call settings stay reachable
            if not _load_cfg()["enabled"] and ident["role"] != "admin":
                return resp
            html = resp.get_data(as_text=True)
            i = html.rfind("</body>")
            if i < 0 or "data-elxc" in html:
                return resp
            tag = ('<link rel="stylesheet" href="/call/widget.css?v=%s">'
                   '<script defer data-elxc src="/call/widget.js?v=%s"></script>' % (ASSET_VER, ASSET_VER))
            resp.set_data(html[:i] + tag + html[i:])
            if "Permissions-Policy" not in resp.headers:
                resp.headers["Permissions-Policy"] = "camera=(self), microphone=(self), display-capture=(self)"
        except Exception as e:
            print("[CALL] inject skipped:", e)
        return resp


def _asset(body, mime):
    resp = Response(body, mimetype=mime.split(";")[0])
    resp.headers["Content-Type"] = mime
    if request.args.get("v") == ASSET_VER:
        resp.headers["Cache-Control"] = "public, max-age=31536000, immutable"
    else:
        resp.headers["Cache-Control"] = "no-cache"
    return resp


# ----------------------------------------------------------------------------
# Public entry point
# ----------------------------------------------------------------------------
def init_videocall(app, host_globals):
    """Called once from bb1005.py:  videocall.init_videocall(app, globals())"""
    global _app, _G
    missing = [k for k in ("is_logged_in", "load_settings", "get_current_client_id",
                           "get_client_by_id", "get_client_auth", "SETTINGS_DIR") if k not in host_globals]
    if missing:
        raise RuntimeError("host app is missing: " + ", ".join(missing))
    _app, _G = app, host_globals
    _install(app)
    threading.Thread(target=_reaper, daemon=True).start()
    _start_https()
    print("[CALL] Video/audio conference module ready (/api/call/*)")


# ----------------------------------------------------------------------------
# Front-end assets (served from /call/widget.js and /call/widget.css)
# ----------------------------------------------------------------------------
WIDGET_JS = r"""(function () {
'use strict';
if (window.__elxCall) return;
window.__elxCall = true;

/* ===================================================================
   eleXify Byte Box — Video / Audio conference widget
   Self-contained (no CDN): works on an offline hotspot.
   Everything is namespaced "elxc-"; nothing global except __elxCall.
   =================================================================== */

/* ---------- helpers ---------- */
const API = '/api/call/';
const $ = (s, r) => (r || document).querySelector(s);
const $$ = (s, r) => Array.from((r || document).querySelectorAll(s));
const sleep = ms => new Promise(r => setTimeout(r, ms));
const clamp = (v, a, b) => Math.max(a, Math.min(b, v));
function h(tag, cls, html) { const e = document.createElement(tag); if (cls) e.className = cls; if (html != null) e.innerHTML = html; return e; }
function playEl(v) { try { const p = v.play(); if (p && p.catch) p.catch(() => {}); } catch (e) { /* ignore */ } }
function safe(fn) { try { return fn(); } catch (e) { console.warn('[call]', e); } }
function initials(n) { n = String(n || '?').trim(); const p = n.split(/\s+/); return ((p[0] || '?').charAt(0) + (p.length > 1 ? p[1].charAt(0) : '')).toUpperCase(); }
function hue(n) { let x = 0; const s = String(n); for (let i = 0; i < s.length; i++) x = (x * 31 + s.charCodeAt(i)) >>> 0; return x % 360; }
function fmtTime(sec) { sec = Math.max(0, Math.floor(sec)); const m = Math.floor(sec / 60), s = sec % 60, hh = Math.floor(m / 60); return (hh ? hh + ':' + String(m % 60).padStart(2, '0') : String(m)) + ':' + String(s).padStart(2, '0'); }
function fmtClock(ts) { try { return new Date(ts * 1000).toLocaleTimeString([], { hour: '2-digit', minute: '2-digit' }); } catch (e) { return ''; } }

/* ---------- icons (inline SVG, no font dependency) ---------- */
const IC = {
  mic: '<path d="M12 1a3 3 0 0 0-3 3v8a3 3 0 0 0 6 0V4a3 3 0 0 0-3-3z"/><path d="M19 10v2a7 7 0 0 1-14 0v-2"/><line x1="12" y1="19" x2="12" y2="23"/><line x1="8" y1="23" x2="16" y2="23"/>',
  micoff: '<line x1="1" y1="1" x2="23" y2="23"/><path d="M9 9v3a3 3 0 0 0 5.12 2.12M15 9.34V4a3 3 0 0 0-5.94-.6"/><path d="M17 16.95A7 7 0 0 1 5 12v-2m14 0v2a7 7 0 0 1-.11 1.23"/><line x1="12" y1="19" x2="12" y2="23"/><line x1="8" y1="23" x2="16" y2="23"/>',
  video: '<polygon points="23 7 16 12 23 17 23 7"/><rect x="1" y="5" width="15" height="14" rx="2" ry="2"/>',
  videooff: '<path d="M16 16v1a2 2 0 0 1-2 2H3a2 2 0 0 1-2-2V7a2 2 0 0 1 2-2h2m5.66 0H14a2 2 0 0 1 2 2v3.34l1 1L23 7v10"/><line x1="1" y1="1" x2="23" y2="23"/>',
  screen: '<rect x="2" y="3" width="20" height="14" rx="2" ry="2"/><line x1="8" y1="21" x2="16" y2="21"/><line x1="12" y1="17" x2="12" y2="21"/>',
  phone: '<path d="M22 16.92v3a2 2 0 0 1-2.18 2 19.79 19.79 0 0 1-8.63-3.07 19.5 19.5 0 0 1-6-6 19.79 19.79 0 0 1-3.07-8.67A2 2 0 0 1 4.11 2h3a2 2 0 0 1 2 1.72 12.84 12.84 0 0 0 .7 2.81 2 2 0 0 1-.45 2.11L8.09 9.91a16 16 0 0 0 6 6l1.27-1.27a2 2 0 0 1 2.11-.45 12.84 12.84 0 0 0 2.81.7A2 2 0 0 1 22 16.92z"/>',
  chat: '<path d="M21 15a2 2 0 0 1-2 2H7l-4 4V5a2 2 0 0 1 2-2h14a2 2 0 0 1 2 2z"/>',
  users: '<path d="M17 21v-2a4 4 0 0 0-4-4H5a4 4 0 0 0-4 4v2"/><circle cx="9" cy="7" r="4"/><path d="M23 21v-2a4 4 0 0 0-3-3.87"/><path d="M16 3.13a4 4 0 0 1 0 7.75"/>',
  more: '<circle cx="12" cy="5" r="1.4"/><circle cx="12" cy="12" r="1.4"/><circle cx="12" cy="19" r="1.4"/>',
  min: '<polyline points="4 14 10 14 10 20"/><polyline points="20 10 14 10 14 4"/><line x1="14" y1="10" x2="21" y2="3"/><line x1="3" y1="21" x2="10" y2="14"/>',
  max: '<polyline points="15 3 21 3 21 9"/><polyline points="9 21 3 21 3 15"/><line x1="21" y1="3" x2="14" y2="10"/><line x1="3" y1="21" x2="10" y2="14"/>',
  sliders: '<line x1="4" y1="21" x2="4" y2="14"/><line x1="4" y1="10" x2="4" y2="3"/><line x1="12" y1="21" x2="12" y2="12"/><line x1="12" y1="8" x2="12" y2="3"/><line x1="20" y1="21" x2="20" y2="16"/><line x1="20" y1="12" x2="20" y2="3"/><line x1="1" y1="14" x2="7" y2="14"/><line x1="9" y1="8" x2="15" y2="8"/><line x1="17" y1="16" x2="23" y2="16"/>',
  flip: '<polyline points="17 1 21 5 17 9"/><path d="M3 11V9a4 4 0 0 1 4-4h14"/><polyline points="7 23 3 19 7 15"/><path d="M21 13v2a4 4 0 0 1-4 4H3"/>',
  lock: '<rect x="3" y="11" width="18" height="11" rx="2" ry="2"/><path d="M7 11V7a5 5 0 0 1 10 0v4"/>',
  pin: '<line x1="12" y1="17" x2="12" y2="22"/><path d="M5 17h14v-1.76a2 2 0 0 0-1.11-1.79l-1.78-.9A2 2 0 0 1 15 10.76V6h1a2 2 0 0 0 0-4H8a2 2 0 0 0 0 4h1v4.76a2 2 0 0 1-1.11 1.79l-1.78.9A2 2 0 0 0 5 15.24z"/>',
  grid: '<rect x="3" y="3" width="7" height="7"/><rect x="14" y="3" width="7" height="7"/><rect x="14" y="14" width="7" height="7"/><rect x="3" y="14" width="7" height="7"/>',
  speaker: '<rect x="3" y="3" width="18" height="18" rx="2" ry="2"/><line x1="3" y1="9" x2="21" y2="9"/><line x1="9" y1="21" x2="9" y2="9"/>',
  smile: '<circle cx="12" cy="12" r="10"/><path d="M8 14s1.5 2 4 2 4-2 4-2"/><line x1="9" y1="9" x2="9.01" y2="9"/><line x1="15" y1="9" x2="15.01" y2="9"/>',
  x: '<line x1="18" y1="6" x2="6" y2="18"/><line x1="6" y1="6" x2="18" y2="18"/>',
  send: '<line x1="22" y1="2" x2="11" y2="13"/><polygon points="22 2 15 22 11 13 2 9 22 2"/>',
  pip: '<rect x="2" y="4" width="20" height="16" rx="2"/><rect x="12" y="12" width="7" height="5" rx="1"/>',
  shield: '<path d="M12 22s8-4 8-10V5l-8-3-8 3v7c0 6 8 10 8 10z"/>',
  check: '<polyline points="20 6 9 17 4 12"/>',
  caret: '<polyline points="6 15 12 9 18 15"/>',
  hand: '<path d="M18 11V6a2 2 0 0 0-4 0v4"/><path d="M14 10V4a2 2 0 0 0-4 0v6"/><path d="M10 10.5V6a2 2 0 0 0-4 0v8"/><path d="M18 8a2 2 0 1 1 4 0v6a8 8 0 0 1-8 8h-2c-2.8 0-4.5-.9-5.9-2.4L3.4 16a2 2 0 0 1 3.2-2.4L8 15"/>'
};
function ic(n, size) { size = size || 22; return '<svg viewBox="0 0 24 24" width="' + size + '" height="' + size + '" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true">' + (IC[n] || '') + '</svg>'; }

/* ---------- i18n (follows the app's own language switch: localStorage 'ui-lang') ---------- */
let LANG = 'en';
function readLang() { try { return localStorage.getItem('ui-lang') === 'fa' ? 'fa' : 'en'; } catch (e) { return 'en'; } }
const TR = {
  en: {
    call: 'Call', video_call: 'Video & audio call', start_meeting: 'Start a meeting', join_meeting: 'Join meeting',
    no_meeting: 'There is no active call right now. You will be notified here as soon as someone starts one.',
    incoming: '{name} is inviting you to a meeting', in_progress: 'Meeting in progress', join: 'Join', dismiss: 'Decline',
    meeting_title: 'Meeting title', default_title: 'Team meeting', invite: 'Who can join', invite_all: 'All members', invite_sel: 'Selected members',
    no_members: 'No members yet. Create them in Settings → Clients.', options: 'Meeting options',
    opt_lobby: 'Waiting room (you admit each person)', opt_chat: 'Members can chat', opt_screen: 'Members can share their screen',
    opt_unmute: 'Members can unmute themselves', opt_video: 'Members can turn on their camera',
    max_quality: 'Maximum video quality', q_auto: 'Auto (recommended)', q_low: 'Low — saves bandwidth', q_medium: 'Standard', q_high: 'HD',
    start_join: 'Start & join', cancel: 'Cancel', call_settings: 'Call settings', save: 'Save', saved: 'Saved',
    enabled: 'Enable video calls', https_on: 'Secure (HTTPS) port for camera & mic', max_part: 'Max participants', default_quality: 'Default quality',
    restart_note: 'HTTPS changes apply after a restart.',
    https_state_on: 'HTTPS listener is running on port {port}', https_state_off: 'HTTPS listener is not running', https_err: 'Error: {err}',
    prejoin: 'Ready to join?', mic: 'Microphone', cam: 'Camera', spk: 'Speaker', quality: 'Quality',
    join_now: 'Join now', ask_join: 'Ask to join', join_listen: 'Join as listener', waiting_host: 'Waiting for the host to let you in…',
    denied: 'The host declined your request.', insecure_title: 'Camera & microphone need a secure connection',
    insecure_body: 'Open this page over HTTPS to use your devices (accept the certificate warning once). You can still join as a listener.',
    open_https: 'Open secure link', perm_denied: 'Access denied — allow camera/microphone in your browser settings.', no_device: 'No camera/microphone found.',
    dev_err: 'Could not start the device.', you: 'You', host: 'Host', presenting: '{name} is presenting', your_screen: 'You are sharing your screen',
    share_screen: 'Share screen', stop_share: 'Stop sharing', raise_hand: 'Raise hand', lower_hand: 'Lower hand', react: 'Reactions',
    people: 'People', chat: 'Chat', leave: 'Leave', end_all: 'End for everyone', minimize: 'Work with files (minimize)', expand: 'Back to meeting',
    fullscreen: 'Full screen', pip: 'Picture in picture', flip: 'Flip camera', settings: 'Devices & quality',
    layout_auto: 'Layout: auto', layout_grid: 'Layout: grid', layout_speaker: 'Layout: speaker', pin: 'Pin', unpin: 'Unpin',
    spotlight: 'Pin for everyone', unspotlight: 'Remove spotlight', mute: 'Mute', cam_off: 'Turn off camera', ask_unmute: 'Ask to unmute',
    ask_cam: 'Ask to turn on camera', remove: 'Remove from meeting', lower: 'Lower hand', mute_all: 'Mute everyone', lock_unmute: 'Also stop members from unmuting',
    lock: 'Lock meeting', lobby: 'Waiting room', host_tools: 'Host controls', waiting: 'Waiting to join', admit: 'Admit', deny: 'Deny', admit_all: 'Admit all',
    msg_ph: 'Message everyone…', chat_off: 'Chat is turned off by the host.', host_muted: 'The host muted your microphone.',
    host_camoff: 'The host turned off your camera.', host_stopshare: 'The host stopped your screen sharing.', host_handdown: 'The host lowered your hand.',
    ask_mic_msg: '{name} asks you to unmute', ask_cam_msg: '{name} asks you to turn on your camera', kicked: 'You were removed from the meeting.',
    ended: 'The meeting has ended.', replaced: 'You joined from another tab or device.', joined: '{name} joined', left: '{name} left',
    hand_up: '{name} raised a hand', not_allowed: 'The host has disabled this for members.', reconnecting: 'Reconnecting…', conn_lost: 'Connection to the device was lost.',
    full: 'The meeting is full.', locked: 'The meeting is locked.', no_access: 'You are not invited to this meeting.', disabled: 'Video calls are disabled.',
    confirm_end: 'End the meeting for everyone?', no_screen: 'Screen sharing is not supported on this device.', turn_on: 'Turn on',
    mic_on: 'Mute', mic_off: 'Unmute', cam_on_t: 'Turn off camera', cam_off_t: 'Turn on camera', listener: 'Listening only', members: 'Members',
    meeting: 'Meeting', network_poor: 'Poor connection', network_ok: 'Good connection', work_hint: 'The call keeps running — keep using the file manager.',
    end_meeting: 'End meeting', error: 'Something went wrong.', starting: 'Starting…', mirror: 'Mirror my video', reaction_sent: 'Sent',
    copy_hint: 'Share this page link with members on the same network.', waiting_n: '{n} waiting', participants: 'participants', in_call: 'In call',
    perm_hint: 'Chat, screen sharing, waiting room and other permissions come from Call settings (⚙ below).',
    new_call: 'Start a new call', calls_now: 'Calls in progress', client_calls: 'Clients can start calls',
    start_denied: 'You are not allowed to start calls. Ask the admin to enable it.', too_many: 'Too many calls are running right now. Try again later.',
    busy_in_call: 'You are already in another call.', host_label: 'Host: {name}', people_n: '{n} in call', end_call: 'End', room_locked: 'Locked', room_full: 'Full',
    going_secure: 'Switching to the secure address for camera & microphone… (accept the certificate warning once)',
    session_changed: 'Your login changed in another tab of this browser. Reloading…',
    notif_enable: 'Get notified about incoming calls, even when this tab is in the background.', notif_enable_btn: 'Enable', declined_hint: 'Call declined. The Call button stays highlighted - tap it any time to join again.', rejoin: 'Join the ongoing meeting',
    https_primary: 'Use the secure address as the main address (required for notifications)',
    ca_title: 'Background notifications (device certificate)',
    ca_steps: 'To get call notifications while the tab is in the background, install this certificate once on each phone/PC (Android: Settings → Security → Install a certificate → CA certificate), then open the secure address.',
    ca_download: 'Download certificate'
  },
  fa: {
    call: 'تماس', video_call: 'تماس تصویری و صوتی', start_meeting: 'شروع جلسه', join_meeting: 'پیوستن به جلسه',
    no_meeting: 'در حال حاضر تماس فعالی وجود ندارد. به‌محض شروع تماس توسط کسی، همین‌جا به شما اطلاع داده می‌شود.',
    incoming: '{name} شما را به یک جلسه دعوت کرده است', in_progress: 'جلسه در حال برگزاری است', join: 'پیوستن', dismiss: 'رد کردن',
    meeting_title: 'عنوان جلسه', default_title: 'جلسهٔ تیمی', invite: 'چه کسانی می‌توانند وارد شوند', invite_all: 'همهٔ اعضا', invite_sel: 'اعضای انتخاب‌شده',
    no_members: 'هنوز عضوی ساخته نشده است. از تنظیمات ← کلاینت‌ها بسازید.', options: 'تنظیمات جلسه',
    opt_lobby: 'اتاق انتظار (ورود هر نفر با تأیید شما)', opt_chat: 'اعضا می‌توانند چت کنند', opt_screen: 'اعضا می‌توانند صفحه را به اشتراک بگذارند',
    opt_unmute: 'اعضا می‌توانند میکروفون خود را روشن کنند', opt_video: 'اعضا می‌توانند دوربین خود را روشن کنند',
    max_quality: 'حداکثر کیفیت تصویر', q_auto: 'خودکار (پیشنهادی)', q_low: 'کم — صرفه‌جویی در پهنای باند', q_medium: 'استاندارد', q_high: 'بالا (HD)',
    start_join: 'شروع و ورود', cancel: 'انصراف', call_settings: 'تنظیمات تماس', save: 'ذخیره', saved: 'ذخیره شد',
    enabled: 'فعال‌سازی تماس تصویری', https_on: 'پورت امن (HTTPS) برای دوربین و میکروفون', max_part: 'حداکثر شرکت‌کننده', default_quality: 'کیفیت پیش‌فرض',
    restart_note: 'تغییرات HTTPS بعد از راه‌اندازی مجدد اعمال می‌شود.',
    https_state_on: 'پورت HTTPS روی {port} فعال است', https_state_off: 'پورت HTTPS فعال نیست', https_err: 'خطا: {err}',
    prejoin: 'آمادهٔ ورود هستید؟', mic: 'میکروفون', cam: 'دوربین', spk: 'بلندگو', quality: 'کیفیت',
    join_now: 'ورود', ask_join: 'درخواست ورود', join_listen: 'ورود به‌عنوان شنونده', waiting_host: 'در انتظار تأیید میزبان…',
    denied: 'میزبان درخواست شما را رد کرد.', insecure_title: 'دوربین و میکروفون به اتصال امن نیاز دارند',
    insecure_body: 'برای استفاده از دوربین و میکروفون، صفحه را با HTTPS باز کنید (هشدار گواهی را یک‌بار بپذیرید). همچنان می‌توانید به‌عنوان شنونده وارد شوید.',
    open_https: 'باز کردن لینک امن', perm_denied: 'دسترسی داده نشد — در تنظیمات مرورگر اجازهٔ دوربین/میکروفون را فعال کنید.', no_device: 'دوربین/میکروفونی پیدا نشد.',
    dev_err: 'راه‌اندازی دستگاه ممکن نشد.', you: 'شما', host: 'میزبان', presenting: '{name} در حال ارائه است', your_screen: 'صفحهٔ شما در حال اشتراک است',
    share_screen: 'اشتراک صفحه', stop_share: 'توقف اشتراک', raise_hand: 'بلند کردن دست', lower_hand: 'پایین آوردن دست', react: 'واکنش‌ها',
    people: 'افراد', chat: 'گفتگو', leave: 'خروج', end_all: 'پایان برای همه', minimize: 'کار با فایل‌ها (کوچک‌سازی)', expand: 'بازگشت به جلسه',
    fullscreen: 'تمام‌صفحه', pip: 'تصویر در تصویر', flip: 'تعویض دوربین', settings: 'دستگاه‌ها و کیفیت',
    layout_auto: 'چیدمان: خودکار', layout_grid: 'چیدمان: شبکه‌ای', layout_speaker: 'چیدمان: سخنران', pin: 'سنجاق', unpin: 'حذف سنجاق',
    spotlight: 'سنجاق برای همه', unspotlight: 'حذف سنجاق برای همه', mute: 'قطع میکروفون', cam_off: 'خاموش کردن دوربین', ask_unmute: 'درخواست روشن کردن میکروفون',
    ask_cam: 'درخواست روشن کردن دوربین', remove: 'حذف از جلسه', lower: 'پایین آوردن دست', mute_all: 'قطع میکروفون همه', lock_unmute: 'اعضا نتوانند میکروفون را دوباره روشن کنند',
    lock: 'قفل کردن جلسه', lobby: 'اتاق انتظار', host_tools: 'کنترل‌های میزبان', waiting: 'در انتظار ورود', admit: 'پذیرش', deny: 'رد', admit_all: 'پذیرش همه',
    msg_ph: 'پیام برای همه…', chat_off: 'گفتگو توسط میزبان غیرفعال شده است.', host_muted: 'میزبان میکروفون شما را قطع کرد.',
    host_camoff: 'میزبان دوربین شما را خاموش کرد.', host_stopshare: 'میزبان اشتراک صفحهٔ شما را متوقف کرد.', host_handdown: 'میزبان دست شما را پایین آورد.',
    ask_mic_msg: '{name} از شما می‌خواهد میکروفون را روشن کنید', ask_cam_msg: '{name} از شما می‌خواهد دوربین را روشن کنید', kicked: 'شما از جلسه حذف شدید.',
    ended: 'جلسه پایان یافت.', replaced: 'از تب یا دستگاه دیگری وارد شدید.', joined: '{name} وارد شد', left: '{name} خارج شد',
    hand_up: '{name} دستش را بلند کرد', not_allowed: 'میزبان این امکان را برای اعضا غیرفعال کرده است.', reconnecting: 'در حال اتصال مجدد…', conn_lost: 'ارتباط با دستگاه قطع شد.',
    full: 'ظرفیت جلسه تکمیل است.', locked: 'جلسه قفل است.', no_access: 'شما به این جلسه دعوت نشده‌اید.', disabled: 'تماس تصویری غیرفعال است.',
    confirm_end: 'جلسه برای همه پایان یابد؟', no_screen: 'اشتراک صفحه در این دستگاه پشتیبانی نمی‌شود.', turn_on: 'روشن کردن',
    mic_on: 'قطع میکروفون', mic_off: 'روشن کردن میکروفون', cam_on_t: 'خاموش کردن دوربین', cam_off_t: 'روشن کردن دوربین', listener: 'فقط شنونده', members: 'اعضا',
    meeting: 'جلسه', network_poor: 'اتصال ضعیف', network_ok: 'اتصال خوب', work_hint: 'تماس ادامه دارد — می‌توانید با مدیریت فایل‌ها کار کنید.',
    end_meeting: 'پایان جلسه', error: 'مشکلی پیش آمد.', starting: 'در حال شروع…', mirror: 'آینه‌ای کردن تصویر من', reaction_sent: 'ارسال شد',
    copy_hint: 'لینک این صفحه را با اعضای همین شبکه به اشتراک بگذارید.', waiting_n: '{n} نفر در انتظار', participants: 'شرکت‌کننده', in_call: 'در تماس',
    perm_hint: 'دسترسی‌ها (چت، اشتراک صفحه، اتاق انتظار و …) از «تنظیمات تماس» (دکمهٔ پایین) خوانده می‌شود.',
    new_call: 'شروع تماس جدید', calls_now: 'تماس‌های در جریان', client_calls: 'کلاینت‌ها می‌توانند تماس برقرار کنند',
    start_denied: 'اجازهٔ برقراری تماس ندارید. از ادمین بخواهید این دسترسی را فعال کند.', too_many: 'هم‌اکنون تعداد تماس‌های فعال زیاد است. کمی بعد دوباره تلاش کنید.',
    busy_in_call: 'شما هم‌اکنون در تماس دیگری هستید.', host_label: 'میزبان: {name}', people_n: '{n} نفر در تماس', end_call: 'پایان', room_locked: 'قفل', room_full: 'پر',
    going_secure: 'در حال انتقال به آدرس امن برای دوربین و میکروفون… (هشدار گواهی را یک‌بار بپذیرید)',
    session_changed: 'ورود شما در تب دیگری از همین مرورگر تغییر کرد. در حال بارگذاری مجدد…',
    notif_enable: 'برای اطلاع از تماس ورودی، حتی وقتی این تب در پس‌زمینه است، اعلان‌ها را فعال کنید.', notif_enable_btn: 'فعال‌سازی', declined_hint: 'تماس رد شد. دکمهٔ «تماس» برجسته می‌ماند؛ هر زمان خواستید روی آن بزنید و دوباره وارد جلسه شوید.', rejoin: 'پیوستن به جلسهٔ در حال برگزاری',
    https_primary: 'استفاده از آدرس امن به‌عنوان آدرس اصلی (برای اعلان‌ها لازم است)',
    ca_title: 'اعلان در پس‌زمینه (گواهی دستگاه)',
    ca_steps: 'برای دریافت اعلان تماس وقتی تب در پس‌زمینه است، این گواهی را یک‌بار روی هر گوشی/رایانه نصب کنید (اندروید: تنظیمات ← امنیت ← نصب گواهی ← گواهی CA) و سپس آدرس امن را باز کنید.',
    ca_download: 'دریافت گواهی'
  }
};
function t(k, vars) {
  let s = (TR[LANG] && TR[LANG][k]) || TR.en[k] || k;
  if (vars) for (const v in vars) s = s.split('{' + v + '}').join(vars[v]);
  return s;
}
function applyI18n(root) {
  root = root || document;
  $$('[data-t]', root).forEach(e => { e.textContent = t(e.getAttribute('data-t')); });
  $$('[data-tt]', root).forEach(e => { const v = t(e.getAttribute('data-tt')); e.title = v; e.setAttribute('aria-label', v); });
  $$('[data-ph]', root).forEach(e => { e.placeholder = t(e.getAttribute('data-ph')); });
}

/* ---------- API ---------- */
async function api(path, body, opts) {
  opts = opts || {};
  const o = { credentials: 'same-origin', headers: { 'X-Requested-With': 'elexify-call' } };
  if (body !== undefined) { o.method = 'POST'; o.headers['Content-Type'] = 'application/json'; o.body = JSON.stringify(body); if (opts.keepalive) o.keepalive = true; }
  if (opts.signal) o.signal = opts.signal;
  const r = await fetch(API + path, o);
  let j = null; try { j = await r.json(); } catch (e) { /* not json */ }
  if (!j) j = { ok: false, msg: 'HTTP ' + r.status };
  j._status = r.status;
  return j;
}

/* ---------- quality presets ---------- */
const Q = {
  low:    { w: 320,  h: 180, fps: 15, v: 150000,  total: 400000,  s: 300000,  sfps: 8 },
  medium: { w: 640,  h: 360, fps: 24, v: 400000,  total: 1000000, s: 800000,  sfps: 12 },
  high:   { w: 1280, h: 720, fps: 30, v: 1200000, total: 2500000, s: 1800000, sfps: 15 }
};

/* ---------- state ---------- */
const S = {
  status: null, me: null, pid: null, room: null, roster: [], waitingList: [], ice: [],
  inCall: false, waiting: false, listener: false, joinedAt: 0, rosterInit: false,
  conns: new Map(), tiles: new Map(), gen: {}, earlyIce: {},
  local: { mic: false, cam: false, screen: false, hand: false },
  track: { audio: null, video: null, screen: null },
  devices: { mic: '', cam: '', spk: '' }, facing: 'user', quality: 'auto', mirror: true, degrade: false,
  since: 0, polling: false, pollAbort: null, netOk: true,
  mode: 'full', layout: 'auto', pinned: null, speaker: null, side: null, unread: 0, chat: [],
  sigBuf: [], sigBusy: false, stateBusy: false, stateDirty: false,
  actx: null, meter: null, wake: null, timers: [], stageSig: ''
};
(function loadPrefs() {
  try {
    const p = JSON.parse(localStorage.getItem('elxc-prefs') || '{}');
    S.devices.mic = p.mic || ''; S.devices.cam = p.cam || ''; S.devices.spk = p.spk || '';
    if (p.quality) { S.quality = p.quality; S.hasQPref = true; }
    if (p.mirror === false) S.mirror = false;
  } catch (e) { /* ignore */ }
})();
function applyServerDefaults(j) { if (j && j.defaults && !S.hasQPref && S.quality !== j.defaults.quality && !S.inCall) S.quality = j.defaults.quality; }
function savePrefs() { S.hasQPref = true; safe(() => localStorage.setItem('elxc-prefs', JSON.stringify({ mic: S.devices.mic, cam: S.devices.cam, spk: S.devices.spk, quality: S.quality, mirror: S.mirror }))); }
const isAdmin = () => !!(S.me && S.me.role === 'admin');
const isHost = () => isAdmin() || !!(S.room && S.me && S.room.host_uid && S.room.host_uid === S.me.uid);   /* admin, or the client who started this call */
const canMedia = () => !!(navigator.mediaDevices && navigator.mediaDevices.getUserMedia);
const canUnmute = () => isHost() || !S.room || S.room.allow_unmute !== false;
const canVideo = () => isHost() || !S.room || S.room.allow_video !== false;
const canScreen = () => isHost() || !S.room || S.room.allow_screen !== false;
const canChat = () => isHost() || !S.room || S.room.allow_chat !== false;

/* ---------- root / toasts ---------- */
let ROOT = null, HDRBTN = null;
function buildRoot() {
  ROOT = h('div', 'elxc'); ROOT.id = 'elxc-root';
  ROOT.innerHTML = '<div class="elxc-toasts" id="elxc-toasts"></div><div class="elxc-invite" id="elxc-invite" hidden></div><div class="elxc-audio" id="elxc-audio" aria-hidden="true"></div>';
  document.body.appendChild(ROOT);
  syncDir();
}
function syncDir() { if (ROOT) { ROOT.dir = LANG === 'fa' ? 'rtl' : 'ltr'; ROOT.lang = LANG; } }
function toast(msg, kind, ms, actions) {
  const box = $('#elxc-toasts'); if (!box) return null;
  const el = h('div', 'elxc-toast' + (kind ? ' ' + kind : ''));
  const sp = h('span'); sp.textContent = msg; el.appendChild(sp);
  (actions || []).forEach(a => {
    const b = h('button', 'elxc-tbtn'); b.type = 'button'; b.textContent = a.label;
    b.onclick = () => { try { a.fn(); } finally { el.remove(); } };
    el.appendChild(b);
  });
  box.appendChild(el);
  while (box.children.length > 4) box.firstChild.remove();
  setTimeout(() => { el.classList.add('out'); setTimeout(() => el.remove(), 250); }, ms || (actions && actions.length ? 12000 : 3600));
  return el;
}

/* ---------- ringtone ---------- */
function ring() {
  safe(() => {
    const AC = window.AudioContext || window.webkitAudioContext; if (!AC) return;
    S.actx = S.actx || new AC();
    if (S.actx.state === 'suspended') S.actx.resume();
    const t0 = S.actx.currentTime;
    [[0, 660], [0.28, 880], [0.56, 660], [0.84, 880]].forEach(([o, f]) => {
      const os = S.actx.createOscillator(), g = S.actx.createGain();
      os.type = 'sine'; os.frequency.value = f;
      g.gain.setValueAtTime(0.0001, t0 + o); g.gain.exponentialRampToValueAtTime(0.18, t0 + o + 0.03); g.gain.exponentialRampToValueAtTime(0.0001, t0 + o + 0.24);
      os.connect(g); g.connect(S.actx.destination); os.start(t0 + o); os.stop(t0 + o + 0.26);
    });
  });
  safe(() => { if (navigator.vibrate) navigator.vibrate([180, 90, 180, 90, 260]); });
}

/* ---------- repeating phone-style ringtone (incoming invitation) ----------
   The whole ring pattern is queued on the Web Audio clock (not on setTimeout), so a throttled background tab
   keeps ringing on time. It stops when: the user joins, declines, the meeting ends, or after RING_MAX_S. */
const RING_PERIOD = 3.6, RING_MAX_S = 45;
const RING = { on: false, timer: 0, tick: 0, t0: 0, gain: null, nodes: [], room: null };
function startRinging(room) {
  stopRinging();
  RING.on = true; RING.room = room; RING.tick = 0; RING.t0 = Date.now();
  safe(() => {
    const AC = window.AudioContext || window.webkitAudioContext; if (!AC) return;
    S.actx = S.actx || new AC();
    if (S.actx.state === 'suspended') S.actx.resume();
    const ctx = S.actx, master = ctx.createGain();
    master.gain.value = 1; master.connect(ctx.destination); RING.gain = master;
    const base = ctx.currentTime + 0.05;
    for (let c = 0; c * RING_PERIOD < RING_MAX_S; c++) {
      [[0, 660], [0.28, 880], [0.56, 660], [0.84, 880]].forEach(([o, f]) => {
        const at = base + c * RING_PERIOD + o, os = ctx.createOscillator(), g = ctx.createGain();
        os.type = 'sine'; os.frequency.value = f;
        g.gain.setValueAtTime(0.0001, at); g.gain.exponentialRampToValueAtTime(0.22, at + 0.03); g.gain.exponentialRampToValueAtTime(0.0001, at + 0.24);
        os.connect(g); g.connect(master); os.start(at); os.stop(at + 0.26); RING.nodes.push(os);
      });
    }
  });
  const buzz = () => safe(() => { if (navigator.vibrate) navigator.vibrate([400, 200, 400]); });
  buzz();
  RING.timer = setInterval(() => {
    RING.tick++;
    if (!RING.on || Date.now() - RING.t0 >= RING_MAX_S * 1000) return stopRinging();
    buzz();
    /* hidden tab: re-raise the OS notification now and then so the phone alerts again, like a real call */
    if (document.hidden && RING.tick % 3 === 0 && RING.room) invitePush(RING.room);
  }, RING_PERIOD * 1000);
}
function stopRinging() {
  if (RING.timer) { clearInterval(RING.timer); RING.timer = 0; }
  RING.on = false; RING.room = null;
  safe(() => { if (navigator.vibrate) navigator.vibrate(0); });
  safe(() => { if (RING.gain) { RING.gain.gain.value = 0; RING.gain.disconnect(); } });
  RING.nodes.forEach(os => safe(() => os.stop()));
  RING.nodes = []; RING.gain = null;
  const b = $('#elxc-invite'); if (b) b.classList.remove('ringing');
}

/* ---------- system notifications ----------
   Works OFFLINE: there is no push server involved. An idle page keeps a long-poll open to the device
   (see watchLoop) and, when a call arrives while the tab is hidden / the window unfocused, asks the
   Service Worker to show a real OS notification. Needs a secure context (the HTTPS port). */
const notifSupported = () => ('Notification' in window) && window.isSecureContext;
let SWREG = null, swTried = false, flashT = 0, flashOrig = '';
async function registerSW() {
  if (SWREG) return SWREG;
  if (swTried || !('serviceWorker' in navigator) || !window.isSecureContext) return null;
  swTried = true;
  try { SWREG = await navigator.serviceWorker.register('/call/sw.js', { scope: '/' }); }
  catch (e) { console.warn('[call] service worker', e); }
  return SWREG;
}
async function swReady() {
  const reg = SWREG || await registerSW();
  if (!reg) return null;
  if (reg.active) return reg;
  return Promise.race([navigator.serviceWorker.ready, sleep(4000).then(() => null)]);
}
async function askNotif() {
  if (!notifSupported()) return 'unsupported';
  let p = Notification.permission;
  if (p === 'default') { try { p = await Notification.requestPermission(); } catch (e) { p = Notification.permission; } }
  if (p === 'granted') registerSW();
  return p;
}
function askNotifQuiet() { if (notifSupported() && Notification.permission === 'default') askNotif(); }
function offerNotif() {
  if (!notifSupported() || Notification.permission !== 'default') return;
  let last = 0; try { last = +localStorage.getItem('elxc-notif-ask') || 0; } catch (e) { /* ignore */ }
  if (Date.now() - last < 7 * 86400000) return;
  safe(() => localStorage.setItem('elxc-notif-ask', String(Date.now())));
  toast(t('notif_enable'), '', 20000, [{ label: t('notif_enable_btn'), fn: () => askNotif() }]);
}
async function sysNotify(title, body, o) {
  o = o || {};
  if (!notifSupported() || Notification.permission !== 'granted') return false;
  const opts = { body: body, tag: o.tag || 'elxc', renotify: true, requireInteraction: !!o.sticky, silent: false, actions: o.actions || [],
    vibrate: o.sticky ? [250, 120, 250, 120, 400] : [120], lang: LANG, dir: LANG === 'fa' ? 'rtl' : 'ltr', data: o.data || {} };
  try { const reg = await swReady(); if (reg) { await reg.showNotification(title, opts); return true; } }
  catch (e) { console.warn('[call] showNotification', e); }
  try {   /* desktop fallback when no Service Worker could be registered (Android Chrome throws here) */
    const fo = Object.assign({}, opts); delete fo.actions; const n = new Notification(title, fo);   /* actions are SW-only */
    n.onclick = () => { safe(() => window.focus()); n.close(); stopFlash(); openLauncher(); };
    return true;
  } catch (e) { return false; }
}
function closeSysNotif(tag) {
  if (!SWREG) return;
  safe(() => SWREG.getNotifications({ tag: tag }).then(l => l.forEach(n => n.close())).catch(() => {}));
}
function flashTitle(msg) {
  if (!document.hidden) return;
  stopFlash(); flashOrig = document.title; let on = false;
  flashT = setInterval(() => { on = !on; document.title = on ? '📞 ' + msg : flashOrig; }, 1000);
}
function stopFlash() { if (flashT) { clearInterval(flashT); flashT = 0; if (flashOrig) document.title = flashOrig; } }
document.addEventListener('visibilitychange', () => { if (!document.hidden) stopFlash(); });
function invitePush(room) {
  return sysNotify(room.title, t('incoming', { name: room.host }), { tag: 'elxc-call', sticky: true, data: { url: '/?call=1' },
    actions: [{ action: 'join', title: t('join') }, { action: 'decline', title: t('dismiss') }] });
}
function notifyInvite(room) {
  flashTitle(room.title);
  if (!document.hidden && document.hasFocus()) return;      /* the in-page banner is already in front of the user */
  invitePush(room);
}
function initNotif() {
  safe(() => { if ('serviceWorker' in navigator) navigator.serviceWorker.addEventListener('message', e => { if (!e.data) return; if (e.data.type === 'elxc-open') { stopFlash(); openLauncher(); } else if (e.data.type === 'elxc-decline') { const rid = announcedRoom || (S.status && S.status.room && S.status.room.id); if (rid) declineInvite({ id: rid }); } }); });
  /* ring() needs an unlocked AudioContext; unlock it on the first touch so it can also ring from a background tab */
  const unlock = () => safe(() => { const AC = window.AudioContext || window.webkitAudioContext; if (!AC) return; S.actx = S.actx || new AC(); if (S.actx.state === 'suspended') S.actx.resume(); });
  document.addEventListener('pointerdown', unlock, { once: true, capture: true });
  document.addEventListener('keydown', unlock, { once: true, capture: true });
}
/* Holding a Web Lock exempts the page from Chrome's background-tab freezing (Energy Saver) */
function keepAlive() { safe(() => { if (navigator.locks && navigator.locks.request) navigator.locks.request('elxc-alive', () => new Promise(() => {})).catch(() => {}); }); }
let firstStatus = false;
function onFirstStatus(j) {
  if (firstStatus) return; firstStatus = true;
  const hs = j.https || {};
  if (!window.isSecureContext) {                 /* plain http: notifications are impossible, move to the secure address if the admin wants that */
    if (!(hs.primary && hs.running && hs.port)) return;
    let tried = false; try { tried = !!sessionStorage.getItem('elxc-sec'); } catch (e) { /* ignore */ }
    if (tried) return;
    safe(() => sessionStorage.setItem('elxc-sec', '1'));
    location.replace('https://' + location.hostname + (hs.port === 443 ? '' : ':' + hs.port) + location.pathname + location.search + location.hash);
    return;
  }
  if (!('Notification' in window)) return;
  if (Notification.permission === 'granted') registerSW();
  else if (Notification.permission === 'default') offerNotif();
}

/* ---------- launcher button + invitation banner + status polling ---------- */
let statusTimer = null, announcedRoom = null, dismissedRoom = null, srvEnabled = true;
function installLauncher() {
  HDRBTN = h('button', 'btn ghost elxc-hdrbtn');
  HDRBTN.type = 'button'; HDRBTN.id = 'elxc-hdrbtn'; HDRBTN.hidden = true;
  HDRBTN.innerHTML = ic('video', 18) + '<span data-t="call"></span><i class="elxc-dot"></i>';
  HDRBTN.setAttribute('data-tt', 'video_call');
  HDRBTN.onclick = () => { if (srvEnabled) askNotifQuiet(); openLauncher(); };
  const anchor = document.getElementById('themeToggle');
  if (anchor && anchor.parentNode && anchor.closest('header')) anchor.parentNode.insertBefore(HDRBTN, anchor);
  else { HDRBTN.classList.add('elxc-fab'); ROOT.appendChild(HDRBTN); }
  applyI18n(HDRBTN);
}
function setLauncherState(room) {
  if (!HDRBTN) return;
  HDRBTN.hidden = !srvEnabled && !isAdminStatus();      /* admin keeps the icon (dimmed) to reach Call settings */
  HDRBTN.classList.toggle('live', !!room);
  HDRBTN.classList.toggle('elxc-off', !srvEnabled);
  const rejoin = !!(room && room.can_join && !room.in_room && dismissedRoom === room.id);
  if (HDRBTN.classList.contains('elxc-rejoin') !== rejoin) {
    HDRBTN.classList.toggle('elxc-rejoin', rejoin);
    HDRBTN.setAttribute('data-tt', rejoin ? 'rejoin' : 'video_call');
    const v = t(rejoin ? 'rejoin' : 'video_call'); HDRBTN.title = v; HDRBTN.setAttribute('aria-label', v);
  }
}
function scheduleStatus(ms) { clearTimeout(statusTimer); statusTimer = setTimeout(pollStatus, ms); }
function applyStatus(j) {
  srvEnabled = j.enabled !== false; S.status = j; applyServerDefaults(j);
  setLauncherState(j.room);
  const r = j.room;
  if (r && r.can_join && !r.in_room && r.host_uid !== (j.me && j.me.uid) && r.id !== announcedRoom && r.id !== dismissedRoom && !modalOpen()) { announcedRoom = r.id; showInvite(r); }
  if (!r) { announcedRoom = null; dismissedRoom = null; hideInvite(); }
  else if (!r.can_join || r.in_room) stopRinging();      /* already in the meeting / can no longer join: stop ringing */
  onFirstStatus(j);
}
async function pollStatus() {
  if (S.inCall || S.waiting) return scheduleStatus(8000);
  let next = document.hidden ? 30000 : 12000;      /* the instant path is watchLoop(); this is only the safety net */
  try {
    const j = await api('status');
    if (j.ok) {
      if (!identityOk(j.me)) return;
      applyStatus(j);
      if (!srvEnabled) next = 60000;
    } else if (j._status === 401) next = 30000;
  } catch (e) { next = 12000; }
  scheduleStatus(next);
}
/* Instant invitations: the server holds this request open until a meeting starts/ends (or 25 s pass) and we
   immediately ask again. fetch callbacks are not throttled in background tabs (setTimeout chains are). */
let watchVer = -1, watchOn = false;
async function watchLoop() {
  if (watchOn) return; watchOn = true; let fails = 0;
  for (;;) {
    if (S.inCall || S.waiting) { await sleep(2500); continue; }
    try {
      const j = await api('watch?v=' + watchVer + '&wait=25');
      if (!j.ok) { await sleep(j._status === 401 ? 30000 : 5000); continue; }
      fails = 0;
      if (typeof j.ver === 'number') watchVer = j.ver;
      if (!S.inCall && !S.waiting && identityOk(j.me)) applyStatus(j);
    } catch (e) { fails++; await sleep(Math.min(10000, 1000 * fails)); }
  }
}
function showInvite(room) {
  const box = $('#elxc-invite'); if (!box) return;
  const adminSelf = isAdminStatus();
  box.innerHTML = '<div class="elxc-inv-ic">' + ic('video', 22) + '</div><div class="elxc-inv-tx"><b></b><span></span></div>' +
    '<button type="button" class="elxc-btn primary" data-a="join"></button><button type="button" class="elxc-btn ghost" data-a="x"></button>';
  $('b', box).textContent = room.title;
  $('span', box).textContent = adminSelf ? t('in_progress') : t('incoming', { name: room.host });
  $('[data-a=join]', box).textContent = t('join'); $('[data-a=x]', box).textContent = t('dismiss');
  $('[data-a=join]', box).onclick = () => { hideInvite(); openLauncher(); };
  $('[data-a=x]', box).onclick = () => declineInvite(room);
  box.hidden = false;
  box.classList.toggle('ringing', !adminSelf);
  if (!adminSelf) { startRinging(room); notifyInvite(room); }
}
/* Decline: stop ringing for THIS meeting. The Call button stays highlighted so the user can still join later. */
function declineInvite(room) {
  dismissedRoom = room.id; hideInvite();
  setLauncherState(S.status && S.status.room);
  toast(t('declined_hint'), '', 6000);
}
function hideInvite() { stopRinging(); const b = $('#elxc-invite'); if (b) b.hidden = true; stopFlash(); closeSysNotif('elxc-call'); }
/* One browser = one login (the app keeps a single session cookie). If another tab logs in as someone
   else, this page's UI is stale and the server would treat us as that other person: reload instead. */
function identityOk(me) {
  if (!me) return true;
  if (!S.bootUid) { S.bootUid = me.uid; return true; }
  if (S.bootUid === me.uid) return true;
  if (S.inCall || S.waiting) endLocal();
  toast(t('session_changed'), 'err', 3000);
  setTimeout(() => location.reload(), 1600);
  return false;
}
const isAdminStatus = () => !!(S.status && S.status.me && S.status.me.role === 'admin');

async function openLauncher() {
  hideInvite();
  if (S.inCall) { setMode('full'); return; }
  if (S.waiting || modalOpen()) return;
  let j;
  try { j = await api('status'); } catch (e) { toast(t('error'), 'err'); return; }
  if (!j.ok) { toast(j.msg || t('error'), 'err'); return; }
  if (!identityOk(j.me)) return;
  S.status = j; S.me = j.me; applyServerDefaults(j); srvEnabled = j.enabled !== false; setLauncherState(j.room);
  if (!srvEnabled) { if (j.me.role === 'admin') openAdminSettings(); else toast(t('disabled')); return; }
  if (goSecure(j)) return;
  const r = j.room, rooms = j.rooms || [];
  if (!r) { if (j.can_start) openStartModal(); else openInfoModal(t('video_call'), t('no_meeting'), caBlock()); return; }
  const mine = r.host_uid === j.me.uid;
  /* one call and nothing else to choose -> join it straight away (old behaviour); otherwise show the call list */
  if (rooms.length <= 1 && (mine || r.in_room || !j.can_start || j.me.role === 'admin')) { joinRoomFlow(r, j); return; }
  openCallHub(j);
}
function joinRoomFlow(r, j) {
  if (r.can_join) { if (j.me.role === 'admin' || r.host_uid === j.me.uid) { S.room = r; quickJoin(); } else openPrejoin(r); }
  else toast(t(r.reason === 'locked' ? 'locked' : r.reason === 'full' ? 'full' : 'no_access'), 'err');
}
/* list of running calls (+ "start a new call" for people who are allowed to) */
function openCallHub(j) {
  const me = j.me, rooms = j.rooms || [];
  const wrap = h('div', 'elxc-form'), box = h('div', 'elxc-hub');
  rooms.forEach(r => {
    const row = h('div', 'elxc-hubrow'), tx = h('div', 'tx'), b = h('b'), sm = h('small');
    b.textContent = r.title; sm.textContent = t('host_label', { name: r.host }) + ' · ' + t('people_n', { n: r.count });
    tx.appendChild(b); tx.appendChild(sm); row.appendChild(tx);
    if (me.role === 'admin' || r.host_uid === me.uid) {
      const e = h('button', 'elxc-btn sm danger'); e.type = 'button'; e.textContent = t('end_call');
      e.onclick = async () => { if (!confirm(t('confirm_end'))) return; await api('end', { room: r.id }); closeModal(true); pollStatus(); };
      row.appendChild(e);
    }
    const jb = h('button', 'elxc-btn sm primary'); jb.type = 'button';
    jb.textContent = r.can_join ? t('join') : t(r.reason === 'locked' ? 'room_locked' : 'room_full'); jb.disabled = !r.can_join;
    jb.onclick = () => { closeModal(true); S.status = j; S.me = j.me; joinRoomFlow(r, j); };
    row.appendChild(jb); box.appendChild(row);
  });
  wrap.appendChild(box);
  const buttons = [{ label: t('cancel'), cls: 'ghost', fn: () => closeModal() }];
  if (j.can_start && !rooms.some(r => r.host_uid === me.uid)) buttons.push({ label: t('new_call'), cls: 'primary', fn: () => { closeModal(true); openStartModal(); } });
  openModal(t('calls_now'), wrap, buttons);
}

/* Camera/mic only work on HTTPS. When the app was opened over plain http and the secure listener is up,
   jump straight to the same page on the secure address (the login cookie is shared, so no new login). */
function goSecure(st) {
  try {
    if (location.protocol !== 'http:' || window.isSecureContext || canMedia()) return false;
    const hs = st && st.https; if (!hs || !hs.running || !hs.port) return false;
    toast(t('going_secure'), '', 6000);
    const url = 'https://' + location.hostname + (hs.port === 443 ? '' : ':' + hs.port) + '/?call=1&back=' + encodeURIComponent(location.href.split('#')[0]);
    setTimeout(() => { location.href = url; }, 700);
    return true;
  } catch (e) { return false; }
}
/* The secure address is used ONLY for the call: when the call is over (or never started) go back to the
   plain-http address the user came from. The "back" target is validated (http, same host) before use. */
function readBackParam() {
  try {
    const q = new URLSearchParams(location.search), b = q.get('back');
    if (location.protocol === 'https:' && b) {
      const u = new URL(b);
      if (u.protocol === 'http:' && u.hostname === location.hostname) sessionStorage.setItem('elxc-back', u.href);
    }
    if (q.has('back') || q.has('call')) history.replaceState(null, '', location.pathname);
  } catch (e) { /* ignore */ }
}
function backUrl() { try { return location.protocol === 'https:' ? sessionStorage.getItem('elxc-back') : null; } catch (e) { return null; } }
function maybeReturn(delay) {
  const b = backUrl(); if (!b) return;
  setTimeout(() => {
    if (S.inCall || S.waiting || modalOpen()) return;
    safe(() => sessionStorage.removeItem('elxc-back'));
    location.href = b;
  }, delay || 300);
}

/* ---------- modal helper ---------- */
let MODAL = null;
const modalOpen = () => !!MODAL;
function openModal(title, bodyEl, buttons, opts) {
  opts = opts || {};
  closeModal(true);
  const ov = h('div', 'elxc-ov'), m = h('div', 'elxc-modal' + (opts.wide ? ' wide' : ''));
  const head = h('div', 'elxc-mh'); const tt = h('b'); tt.textContent = title; head.appendChild(tt);
  const x = h('button', 'elxc-ibtn', ic('x', 18)); x.type = 'button'; x.onclick = () => closeModal(); head.appendChild(x);
  const body = h('div', 'elxc-mb'); body.appendChild(bodyEl);
  const foot = h('div', 'elxc-mf');
  (buttons || []).forEach(b => {
    const bt = h('button', 'elxc-btn ' + (b.cls || '')); bt.type = 'button'; bt.textContent = b.label;
    bt.onclick = async () => { bt.disabled = true; try { await b.fn(bt); } finally { bt.disabled = false; } };
    foot.appendChild(bt);
  });
  m.appendChild(head); m.appendChild(body); if (buttons && buttons.length) m.appendChild(foot);
  ov.appendChild(m);
  ov.addEventListener('mousedown', e => { if (e.target === ov && !opts.sticky) closeModal(); });
  ROOT.appendChild(ov);
  MODAL = { ov, m, onClose: opts.onClose, body, foot };
  return MODAL;
}
function closeModal(silent) {
  if (!MODAL) return;
  const mm = MODAL; MODAL = null;
  mm.ov.remove();
  if (!silent && mm.onClose) safe(mm.onClose);
  if (!silent) maybeReturn(350);
}
/* Certificate download (needed once per device for background notifications). Open to every logged-in user. */
function caBlock() {
  const hs = S.status && S.status.https; if (!(hs && hs.ca)) return null;
  const d = h('div', 'elxc-f elxc-ca', '<span data-t="ca_title"></span><p class="elxc-sub" data-t="ca_steps"></p><a class="elxc-btn" href="/call/ca.crt" download data-t="ca_download"></a>');
  applyI18n(d); return d;
}
function openInfoModal(title, text, extra) {
  const b = h('div'); const p = h('p', 'elxc-info'); p.textContent = text; b.appendChild(p); if (extra) b.appendChild(extra);
  openModal(title, b, [{ label: 'OK', cls: 'primary', fn: () => closeModal() }]);
}
function switchRow(label, checked) {
  const l = h('label', 'elxc-row'); const sp = h('span'); sp.textContent = label;
  const c = h('input'); c.type = 'checkbox'; c.checked = !!checked; const sw = h('i', 'elxc-sw');
  l.appendChild(sp); l.appendChild(c); l.appendChild(sw);
  return { row: l, input: c };
}
function qualityOptions(withAuto) {
  const o = [];
  if (withAuto) o.push(['auto', t('q_auto')]);
  o.push(['low', t('q_low')], ['medium', t('q_medium')], ['high', t('q_high')]);
  return o.map(x => '<option value="' + x[0] + '">' + x[1] + '</option>').join('');
}

/* ---------- admin: start a meeting ---------- */
async function openStartModal() {
  const wrap = h('div', 'elxc-form');
  wrap.innerHTML =
    '<label class="elxc-f"><span data-t="meeting_title"></span><input type="text" maxlength="80" class="elxc-in" id="elxc-s-title"></label>' +
    '<div class="elxc-f"><span data-t="invite"></span><div class="elxc-seg"><label><input type="radio" name="elxc-inv" value="all" checked><i data-t="invite_all"></i></label><label><input type="radio" name="elxc-inv" value="sel"><i data-t="invite_sel"></i></label></div>' +
    '<div class="elxc-members" id="elxc-s-members" hidden></div></div>' +
    '<p class="elxc-sub" data-t="perm_hint"></p>';
  const title = $('#elxc-s-title', wrap); title.value = t('default_title');
  applyI18n(wrap);
  const box = $('#elxc-s-members', wrap);
  if (!isAdmin()) { const ph = $('[data-t=perm_hint]', wrap); if (ph) ph.hidden = true; }
  const sel = new Set();
  $$('input[name=elxc-inv]', wrap).forEach(r => r.onchange = () => { box.hidden = $('input[name=elxc-inv]:checked', wrap).value === 'all'; });
  api('members').then(j => {
    if (!j.ok || !j.members.length) { box.innerHTML = ''; const p = h('p', 'elxc-sub'); p.textContent = t('no_members'); box.appendChild(p); return; }
    j.members.forEach(m => {
      const l = h('label', 'elxc-mem'); const c = h('input'); c.type = 'checkbox';
      c.onchange = () => { c.checked ? sel.add(m.cid) : sel.delete(m.cid); };
      const av = h('i', 'elxc-av sm'); av.style.setProperty('--h', hue(m.username)); av.textContent = initials(m.username);
      const nm = h('span'); nm.textContent = m.username;
      l.appendChild(c); l.appendChild(av); l.appendChild(nm); box.appendChild(l);
    });
  }).catch(() => {});
  const gear = h('button', 'elxc-btn ghost'); gear.type = 'button'; gear.innerHTML = ic('sliders', 16) + '<span></span>'; $('span', gear).textContent = t('call_settings');
  gear.onclick = () => openAdminSettings();
  const m = openModal(t('start_meeting'), wrap, [
    { label: t('cancel'), cls: 'ghost', fn: () => closeModal() },
    { label: t('start_join'), cls: 'primary', fn: async () => {
      const mode = ($('input[name=elxc-inv]:checked', wrap) || {}).value;
      const body = { title: title.value.trim() || t('default_title'), invite: mode === 'all' ? 'all' : Array.from(sel) };
      if (mode !== 'all' && !body.invite.length) { toast(t('invite_sel'), 'err'); return; }
      const j = await api('start', body);
      if (!j.ok && j._status !== 409) { toast(j._status === 403 ? t('start_denied') : j._status === 429 ? t('too_many') : (j.msg || t('error')), 'err'); return; }
      closeModal(true); autoJoinAsHost();
    } }
  ], { wide: true });
  if (isAdmin()) m.foot.insertBefore(gear, m.foot.firstChild);
}
async function autoJoinAsHost() {
  const j = await api('status');
  if (!(j.ok && j.room)) { toast(t('error'), 'err'); return; }
  if (!identityOk(j.me)) return;
  S.status = j; S.me = j.me; S.room = j.room;
  await quickJoin();
}

/* ---------- admin: call settings ---------- */
async function openAdminSettings() {
  const j = await api('settings');
  if (!j.ok) { toast(j.msg || t('error'), 'err'); return; }
  const c = j.settings, hs = j.https || {};
  const wrap = h('div', 'elxc-form');
  wrap.innerHTML =
    '<div class="elxc-opts" id="elxc-c-sw"></div>' +
    '<div class="elxc-grid2"><label class="elxc-f"><span data-t="max_part"></span><input type="number" min="2" max="16" class="elxc-in" id="elxc-c-max"></label>' +
    '<label class="elxc-f"><span data-t="default_quality"></span><select class="elxc-in" id="elxc-c-q">' + qualityOptions(true) + '</select></label></div>' +
    '<div class="elxc-f"><span data-t="options"></span><div class="elxc-opts" id="elxc-c-md"></div></div>' +
    '<label class="elxc-f"><span data-t="max_quality"></span><select class="elxc-in" id="elxc-c-mq">' + qualityOptions(false) + '</select></label>' +
    '<label class="elxc-f"><span>HTTPS port</span><input type="number" min="1024" max="65535" class="elxc-in" id="elxc-c-port"></label>' +
    '<p class="elxc-sub" id="elxc-c-hs"></p>' +
    '<div class="elxc-f" id="elxc-c-ca"><span data-t="ca_title"></span><p class="elxc-sub" data-t="ca_steps"></p><a class="elxc-btn" href="/call/ca.crt" download data-t="ca_download"></a></div>' +
''; 
  const sw = { enabled: switchRow(t('enabled'), c.enabled), allow_client_calls: switchRow(t('client_calls'), j.client_calls !== false), https_enabled: switchRow(t('https_on'), c.https_enabled), https_primary: switchRow(t('https_primary'), c.https_primary) };
  Object.keys(sw).forEach(k => $('#elxc-c-sw', wrap).appendChild(sw[k].row));
  const mdv = c.meeting_defaults || {};
  const mdsw = { lobby: switchRow(t('opt_lobby'), mdv.lobby), allow_chat: switchRow(t('opt_chat'), mdv.allow_chat), allow_screen: switchRow(t('opt_screen'), mdv.allow_screen), allow_unmute: switchRow(t('opt_unmute'), mdv.allow_unmute), allow_video: switchRow(t('opt_video'), mdv.allow_video) };
  Object.keys(mdsw).forEach(k => $('#elxc-c-md', wrap).appendChild(mdsw[k].row));
  $('#elxc-c-mq', wrap).value = mdv.max_quality || 'high';
  $('#elxc-c-max', wrap).value = c.max_participants; $('#elxc-c-q', wrap).value = c.default_quality; $('#elxc-c-port', wrap).value = c.https_port;
  const hsEl = $('#elxc-c-hs', wrap);
  hsEl.textContent = hs.running ? t('https_state_on', { port: hs.port }) : (hs.error ? t('https_err', { err: hs.error }) : t('https_state_off'));
  $('#elxc-c-ca', wrap).hidden = !hs.ca;
  applyI18n(wrap);
  openModal(t('call_settings'), wrap, [
    { label: t('cancel'), cls: 'ghost', fn: () => closeModal() },
    { label: t('save'), cls: 'primary', fn: async () => {
      const body = { max_participants: +$('#elxc-c-max', wrap).value, default_quality: $('#elxc-c-q', wrap).value, https_port: +$('#elxc-c-port', wrap).value };
      Object.keys(sw).forEach(k => body[k] = sw[k].input.checked);
      body.meeting_defaults = { max_quality: $('#elxc-c-mq', wrap).value };
      Object.keys(mdsw).forEach(k => body.meeting_defaults[k] = mdsw[k].input.checked);
      const r = await api('settings', body);
      if (!r.ok) { toast(r.msg || t('error'), 'err'); return; }
      toast(t('saved') + (r.restart_needed ? ' — ' + t('restart_note') : ''), 'ok');
      scheduleStatus(200);          /* refresh the icon right away (enabled / disabled) */
      closeModal(true);
    } }
  ]);
}

/* ===================================================================
   Local media
   =================================================================== */
function effQuality() {
  const order = ['low', 'medium', 'high'];
  const sel = S.quality === 'auto' ? 'medium' : S.quality;
  const cap = (S.room && S.room.max_quality) || 'high';
  let i = Math.min(order.indexOf(sel), order.indexOf(cap));
  if (S.quality === 'auto' && S.degrade) i = 0;
  return order[Math.max(0, i)];
}
function camConstraints() {
  const q = Q[effQuality()];
  const c = { width: { ideal: q.w }, height: { ideal: q.h }, frameRate: { ideal: q.fps, max: q.fps + 6 } };
  if (S.devices.cam) c.deviceId = { exact: S.devices.cam }; else c.facingMode = S.facing;
  return c;
}
async function gum(constraints) {
  if (!canMedia()) throw Object.assign(new Error('insecure'), { name: 'InsecureContext' });
  return navigator.mediaDevices.getUserMedia(constraints);
}
function mediaError(e) {
  console.warn('[call] media error', e);
  const n = e && e.name;
  if (n === 'NotAllowedError' || n === 'SecurityError') toast(t('perm_denied'), 'err', 6000);
  else if (n === 'NotFoundError' || n === 'OverconstrainedError') toast(t('no_device'), 'err');
  else if (n === 'InsecureContext') toast(t('insecure_title'), 'err');
  else toast(t('dev_err'), 'err');
}
async function acquireMic() {
  const c = { echoCancellation: true, noiseSuppression: true, autoGainControl: true, channelCount: 1 };
  if (S.devices.mic) c.deviceId = { ideal: S.devices.mic };
  const st = await gum({ audio: c });
  return st.getAudioTracks()[0];
}
async function acquireCam() {
  try { const st = await gum({ video: camConstraints() }); return st.getVideoTracks()[0]; }
  catch (e) {
    if (e && e.name === 'OverconstrainedError' && S.devices.cam) { S.devices.cam = ''; const st = await gum({ video: camConstraints() }); return st.getVideoTracks()[0]; }
    throw e;
  }
}
function replaceLocal(kind, track) {
  const old = S.track[kind];
  S.track[kind] = track;
  S.conns.forEach(c => c.send(kind, track));
  if (old && old !== track) safe(() => old.stop());
  if (track) track.onended = () => onLocalEnded(kind, track);
}
function stopLocal(kind) { replaceLocal(kind, null); }
function onLocalEnded(kind, track) {
  if (S.track[kind] !== track) return;
  S.track[kind] = null; S.conns.forEach(c => c.send(kind, null));
  if (kind === 'audio') { S.local.mic = false; stopMeter(); }
  if (kind === 'video') S.local.cam = false;
  if (kind === 'screen') S.local.screen = false;
  refreshAll(); pushState();
}
async function setMic(on) {
  if (on && !canUnmute()) { toast(t('not_allowed'), 'err'); return false; }
  if (on && !S.track.audio) {
    try { replaceLocal('audio', await acquireMic()); startMeter(); } catch (e) { mediaError(e); return false; }
  }
  if (S.track.audio) S.track.audio.enabled = !!on;
  S.local.mic = !!on && !!S.track.audio;
  refreshAll(); pushState();
  return S.local.mic === !!on;
}
async function setCam(on) {
  if (on) {
    if (!canVideo()) { toast(t('not_allowed'), 'err'); return false; }
    try { const tr = await acquireCam(); safe(() => { tr.contentHint = 'motion'; }); replaceLocal('video', tr); S.local.cam = true; }
    catch (e) { mediaError(e); return false; }
  } else { stopLocal('video'); S.local.cam = false; }
  refreshAll(); pushState(); applyBitrates(); refreshDevices();
  return true;
}
async function flipCamera() {
  S.facing = S.facing === 'user' ? 'environment' : 'user'; S.devices.cam = '';
  if (S.local.cam) { try { replaceLocal('video', await acquireCam()); refreshAll(); applyBitrates(); } catch (e) { mediaError(e); } }
}
async function setScreen(on) {
  if (on) {
    if (!canScreen()) { toast(t('not_allowed'), 'err'); return; }
    if (!(navigator.mediaDevices && navigator.mediaDevices.getDisplayMedia)) { toast(t('no_screen'), 'err'); return; }
    try {
      const q = Q[effQuality()];
      const st = await navigator.mediaDevices.getDisplayMedia({ video: { frameRate: { ideal: q.sfps, max: 15 }, width: { max: 1920 }, height: { max: 1080 } }, audio: false });
      const tr = st.getVideoTracks()[0]; safe(() => { tr.contentHint = 'detail'; });
      replaceLocal('screen', tr); S.local.screen = true;
    } catch (e) { if (e && e.name !== 'NotAllowedError') mediaError(e); return; }
  } else { stopLocal('screen'); S.local.screen = false; }
  S.pinned = null; refreshAll(); pushState(); applyBitrates();
}
async function toggleHand() { S.local.hand = !S.local.hand; refreshAll(); pushState(); }
async function changeMic(id) {
  S.devices.mic = id; savePrefs();
  if (S.track.audio) { const was = S.track.audio.enabled; try { const tr = await acquireMic(); tr.enabled = was; replaceLocal('audio', tr); startMeter(); } catch (e) { mediaError(e); } }
}
async function changeCam(id) {
  S.devices.cam = id; savePrefs();
  if (S.local.cam) { try { replaceLocal('video', await acquireCam()); refreshAll(); applyBitrates(); } catch (e) { mediaError(e); } }
}
function changeSpk(id) { S.devices.spk = id; savePrefs(); $$('audio', $('#elxc-audio')).forEach(a => applySink(a)); }
function applySink(a) { if (S.devices.spk && a.setSinkId) a.setSinkId(S.devices.spk).catch(() => {}); }
function changeQuality(q) {
  S.quality = q; savePrefs();
  if (S.track.video) safe(() => S.track.video.applyConstraints(camConstraints()).catch(() => {}));
  applyBitrates();
}
function stopAllLocal() {
  ['audio', 'video', 'screen'].forEach(k => { const tr = S.track[k]; S.track[k] = null; if (tr) safe(() => tr.stop()); });
  S.local = { mic: false, cam: false, screen: false, hand: false };
  stopMeter();
}

/* ---------- audio level meter (local) ---------- */
function startMeter() {
  stopMeter();
  const tr = S.track.audio; if (!tr) return;
  safe(() => {
    const AC = window.AudioContext || window.webkitAudioContext; if (!AC) return;
    S.actx = S.actx || new AC();
    const src = S.actx.createMediaStreamSource(new MediaStream([tr]));
    const an = S.actx.createAnalyser(); an.fftSize = 512; src.connect(an);
    S.meter = { src, an, buf: new Uint8Array(an.fftSize) };
  });
}
function stopMeter() { if (S.meter) { safe(() => S.meter.src.disconnect()); S.meter = null; } }
function localLevel() {
  const m = S.meter; if (!m || !S.local.mic) return 0;
  m.an.getByteTimeDomainData(m.buf);
  let s = 0; for (let i = 0; i < m.buf.length; i++) { const x = (m.buf[i] - 128) / 128; s += x * x; }
  return Math.sqrt(s / m.buf.length);
}

/* ---------- device enumeration ---------- */
async function refreshDevices() {
  if (!(navigator.mediaDevices && navigator.mediaDevices.enumerateDevices)) return;
  let list = []; try { list = await navigator.mediaDevices.enumerateDevices(); } catch (e) { return; }
  const by = k => list.filter(d => d.kind === k);
  const fill = (sel, devs, cur, label) => {
    if (!sel) return;
    sel.innerHTML = '';
    if (!devs.length) { const o = h('option'); o.value = ''; o.textContent = '—'; sel.appendChild(o); sel.disabled = true; return; }
    sel.disabled = false;
    devs.forEach((d, i) => { const o = h('option'); o.value = d.deviceId; o.textContent = d.label || (label + ' ' + (i + 1)); sel.appendChild(o); });
    const act = S.track[sel.dataset.kind] && S.track[sel.dataset.kind].getSettings ? S.track[sel.dataset.kind].getSettings().deviceId : '';
    sel.value = devs.some(d => d.deviceId === cur) ? cur : (devs.some(d => d.deviceId === act) ? act : devs[0].deviceId);
  };
  $$('select[data-dev=mic]').forEach(s => { s.dataset.kind = 'audio'; fill(s, by('audioinput'), S.devices.mic, t('mic')); });
  $$('select[data-dev=cam]').forEach(s => { s.dataset.kind = 'video'; fill(s, by('videoinput'), S.devices.cam, t('cam')); });
  $$('select[data-dev=spk]').forEach(s => { s.dataset.kind = 'out'; fill(s, by('audiooutput'), S.devices.spk, t('spk')); const ok = 'setSinkId' in HTMLMediaElement.prototype; s.closest('.elxc-f') && (s.closest('.elxc-f').hidden = !ok || !by('audiooutput').length); });
}
if (navigator.mediaDevices && navigator.mediaDevices.addEventListener) navigator.mediaDevices.addEventListener('devicechange', () => refreshDevices());

/* ===================================================================
   Pre-join screen (green room)
   =================================================================== */
let PRE = null;
function openPrejoin(room) {
  const media = canMedia();
  S.room = room;
  const lobby = room.lobby && !isHost();
  const wrap = h('div', 'elxc-pre');
  wrap.innerHTML =
    '<div class="elxc-pre-l"><div class="elxc-prev"><video muted playsinline autoplay></video><div class="elxc-av big"><span></span></div>' +
    '<div class="elxc-prev-ctl"><button type="button" class="elxc-rbtn" data-a="mic"></button><button type="button" class="elxc-rbtn" data-a="cam"></button></div>' +
    '<div class="elxc-meter"><i></i></div></div></div>' +
    '<div class="elxc-pre-r"><h4></h4><p class="elxc-sub"></p>' +
    '<div class="elxc-warn" id="elxc-p-warn" hidden><b data-t="insecure_title"></b><span data-t="insecure_body"></span><a class="elxc-btn primary" target="_self" data-t="open_https"></a></div>' +
    '<label class="elxc-f"><span data-t="mic"></span><select class="elxc-in" data-dev="mic"></select></label>' +
    '<label class="elxc-f"><span data-t="cam"></span><select class="elxc-in" data-dev="cam"></select></label>' +
    '<label class="elxc-f"><span data-t="spk"></span><select class="elxc-in" data-dev="spk"></select></label>' +
    '<label class="elxc-f"><span data-t="quality"></span><select class="elxc-in" id="elxc-p-q">' + qualityOptions(true) + '</select></label></div>';
  $('h4', wrap).textContent = room.title;
  $('.elxc-sub', wrap).textContent = t('incoming', { name: room.host });
  { const cb = caBlock(); if (cb) $('.elxc-pre-r', wrap).appendChild(cb); }
  const av = $('.elxc-av', wrap); av.style.setProperty('--h', hue(S.me.name)); $('span', av).textContent = initials(S.me.name);
  const q = $('#elxc-p-q', wrap); q.value = S.quality; q.onchange = () => { S.quality = q.value; savePrefs(); };
  const video = $('video', wrap), meterEl = $('.elxc-meter i', wrap);
  const btnMic = $('[data-a=mic]', wrap), btnCam = $('[data-a=cam]', wrap);
  const paint = () => {
    btnMic.innerHTML = ic(S.local.mic ? 'mic' : 'micoff', 20); btnMic.classList.toggle('off', !S.local.mic); btnMic.title = S.local.mic ? t('mic_on') : t('mic_off');
    btnCam.innerHTML = ic(S.local.cam ? 'video' : 'videooff', 20); btnCam.classList.toggle('off', !S.local.cam); btnCam.title = S.local.cam ? t('cam_on_t') : t('cam_off_t');
    const tr = S.track.video;
    if (tr && S.local.cam) { if (!video.srcObject || video.srcObject.getVideoTracks()[0] !== tr) video.srcObject = new MediaStream([tr]); video.style.display = ''; av.style.display = 'none'; video.classList.toggle('mirror', S.mirror && S.facing === 'user'); playEl(video); }
    else { video.srcObject = null; video.style.display = 'none'; av.style.display = ''; }
  };
  S.cbPre = paint;
  btnMic.onclick = async () => { await setMic(!S.local.mic); paint(); };
  btnCam.onclick = async () => { await setCam(!S.local.cam); paint(); };
  $('select[data-dev=mic]', wrap).onchange = e => changeMic(e.target.value);
  $('select[data-dev=cam]', wrap).onchange = e => changeCam(e.target.value);
  $('select[data-dev=spk]', wrap).onchange = e => changeSpk(e.target.value);
  let meterRaf = 0;
  const tick = () => { meterEl.style.width = clamp(localLevel() * 320, 0, 100) + '%'; meterRaf = requestAnimationFrame(tick); };
  const stopPre = (keep) => { cancelAnimationFrame(meterRaf); S.cbPre = null; if (!keep) { stopAllLocal(); S.room = null; } video.srcObject = null; };
  const warn = $('#elxc-p-warn', wrap);
  if (!media) {
    warn.hidden = false;
    const a = $('a', warn), port = S.status && S.status.https && S.status.https.running ? S.status.https.port : 0;
    if (port) a.href = 'https://' + location.hostname + (port === 443 ? '' : ':' + port) + '/?call=1'; else a.style.display = 'none';
    btnMic.disabled = btnCam.disabled = true;
  }
  const doJoin = async (listener) => { S.listener = !!listener; stopPre(true); closeModal(true); await joinFlow(); };
  const buttons = [{ label: t('cancel'), cls: 'ghost', fn: () => closeModal() }];
  if (isHost()) buttons.unshift({ label: t('end_meeting'), cls: 'danger', fn: async () => { if (confirm(t('confirm_end'))) { await api('end', { room: room.id }); stopPre(false); closeModal(true); pollStatus(); } } });
  if (!media) buttons.push({ label: t('join_listen'), cls: 'primary', fn: () => doJoin(true) });
  else buttons.push({ label: lobby ? t('ask_join') : t('join_now'), cls: 'primary', fn: () => doJoin(false) });
  S.mode = 'full';
  openModal(t('prejoin'), wrap, buttons, { wide: true, onClose: () => stopPre(false) });
  applyI18n(wrap);
  paint(); tick();
  if (media) {
    // Ask for the devices right away so the preview is live (labels also become available).
    (async () => {
      try { replaceLocal('audio', await acquireMic()); S.track.audio.enabled = true; S.local.mic = true; startMeter(); } catch (e) { if (e && e.name !== 'NotFoundError') mediaError(e); }
      if (canVideo()) { try { replaceLocal('video', await acquireCam()); S.local.cam = true; } catch (e) { if (e && e.name !== 'NotFoundError' && e.name !== 'NotAllowedError') mediaError(e); } }
      paint(); refreshDevices();
    })();
  }
}

/* ===================================================================
   Join / leave
   =================================================================== */
async function joinFlow() {
  const j = await api('join', { room: S.room && S.room.id });
  if (!j.ok) {
    stopAllLocal(); S.room = null;
    toast(j._status === 423 ? t('locked') : j._status === 409 ? t('full') : j._status === 403 ? t('no_access') : (j.msg === 'no_meeting' ? t('ended') : (j.msg || t('error'))), 'err', 5000);
    pollStatus(); return false;
  }
  if (j.me && !identityOk(j.me)) { api('leave', { pid: j.pid }); return false; }
  S.pid = j.pid; S.me = j.me; S.since = 0; S.rosterInit = false; S.chat = []; S.unread = 0;
  if (j.waiting === true) {
    S.waiting = true; showWaiting(j.room); pollLoop(); return true;
  }
  beginCall(j); return true;
}
function showWaiting(room) {
  const b = h('div', 'elxc-waiting', '<div class="elxc-spin"></div><p></p>');
  $('p', b).textContent = t('waiting_host');
  const m = openModal(room && room.title || t('meeting'), b, [{ label: t('cancel'), cls: 'ghost', fn: () => { api('leave', { pid: S.pid }); endLocal(); } }], { sticky: true });
}
function beginCall(j) {
  closeModal(true);
  S.inCall = true; S.waiting = false; S.joinedAt = Date.now();
  S.room = j.room; S.roster = j.roster || []; S.ice = j.ice || S.ice || []; S.waitingList = j.waiting_list || [];
  S.chat = (j.chat || []).slice(); S.unread = 0; S.mode = 'full'; S.pinned = null; S.speaker = null; S.stageSig = '';
  if (S.local.mic && !S.track.audio) S.local.mic = false;
  if (S.track.audio) S.track.audio.enabled = S.local.mic;
  buildWindow(); showWindow();
  S.roster.filter(p => p.pid !== S.pid).forEach(p => connectTo(p.pid));
  S.rosterInit = true;
  if (!S.polling) pollLoop();
  startLoops(); requestWake(); startMeter();
  pushState(true); refreshAll(); renderChat(); refreshDevices();
  if (S.listener) toast(t('listener'), '', 3000);
}
function onAdmitted(ev) { if (!S.waiting) return; beginCall(ev); }

function endLocal(msg) {
  const was = S.inCall || S.waiting;
  S.polling = false; safe(() => S.pollAbort && S.pollAbort.abort());
  S.conns.forEach(c => c.close()); S.conns.clear();
  stopAllLocal(); stopLoops(); releaseWake();
  S.pid = null; S.inCall = false; S.waiting = false; S.listener = false; S.room = null; S.roster = []; S.waitingList = [];
  S.tiles.forEach(tl => tl.el.remove()); S.tiles.clear(); S.earlyIce = {}; S.gen = {}; S.sigBuf = []; S.chat = [];
  hideWindow(); closeModal(true);
  $('#elxc-audio') && ($('#elxc-audio').innerHTML = '');
  if (document.fullscreenElement) safe(() => document.exitFullscreen());
  if (msg) toast(msg, '', 5000);
  announcedRoom = null; scheduleStatus(600);
  if (was) maybeReturn(msg ? 2200 : 400);
  return was;
}
async function leaveCall(endForAll) {
  const pid = S.pid; if (!pid) return;
  if (endForAll) await api('host', { pid, action: 'end' }).catch(() => {});
  else api('leave', { pid }).catch(() => {});
  endLocal();
}
function handleGone() { if (S.inCall || S.waiting) endLocal(t('ended')); }

window.addEventListener('pagehide', () => {
  if (S.pid) safe(() => fetch(API + 'leave', { method: 'POST', credentials: 'same-origin', keepalive: true, headers: { 'Content-Type': 'application/json', 'X-Requested-With': 'elexify-call' }, body: JSON.stringify({ pid: S.pid }) }));
});
window.addEventListener('beforeunload', e => { if (S.inCall) { e.preventDefault(); e.returnValue = ''; } });

/* ---------- screen wake lock (mobile) ---------- */
async function requestWake() { try { if (navigator.wakeLock && !S.wake) S.wake = await navigator.wakeLock.request('screen'); } catch (e) { /* ignore */ } }
function releaseWake() { safe(() => { if (S.wake) S.wake.release(); }); S.wake = null; }
document.addEventListener('visibilitychange', () => {
  if (!document.hidden && S.inCall) { S.wake = null; requestWake(); ['video', 'audio'].forEach(k => { const tr = S.track[k]; if (tr && tr.readyState === 'ended') onLocalEnded(k, tr); }); }
});

/* ===================================================================
   Signalling transport (ordered, batched)
   =================================================================== */
function sig(to, data) { S.sigBuf.push({ to, data }); if (!S.sigBusy) flushSig(); }
async function flushSig() {
  S.sigBusy = true;
  try {
    await sleep(25);          // batch ICE bursts into one request
    while (S.sigBuf.length && S.pid) {
      const msgs = S.sigBuf.splice(0, 32);
      try { const r = await api('signal', { pid: S.pid, msgs }); if (r._status === 410) { handleGone(); break; } }
      catch (e) { S.sigBuf.unshift(...msgs); await sleep(600); }
    }
  } finally { S.sigBusy = false; }
}
async function pushState(force) {
  if (!S.pid || !S.inCall) return;
  if (S.stateBusy) { S.stateDirty = true; return; }
  S.stateBusy = true;
  try {
    do {
      S.stateDirty = false;
      const r = await api('state', { pid: S.pid, mic: S.local.mic, cam: S.local.cam, screen: S.local.screen, hand: S.local.hand });
      if (r._status === 410) { handleGone(); return; }
      if (r.ok && r.rejected && r.rejected.length) {
        if (r.rejected.includes('mic')) { if (S.track.audio) S.track.audio.enabled = false; S.local.mic = false; }
        if (r.rejected.includes('cam')) { stopLocal('video'); S.local.cam = false; }
        if (r.rejected.includes('screen')) { stopLocal('screen'); S.local.screen = false; }
        toast(t('not_allowed'), 'err'); refreshAll();
      }
    } while (S.stateDirty);
  } catch (e) { /* the next change retries */ }
  finally { S.stateBusy = false; }
}

/* ===================================================================
   WebRTC mesh connection (one per remote participant)
   Fixed 3 transceivers: [0] mic  [1] camera  [2] screen.
   The "initiator" (newcomer) always makes the offer, so there is no glare;
   replaceTrack() handles every on/off without renegotiation.
   =================================================================== */
const ROLES = ['audio', 'video', 'screen'];
class Conn {
  constructor(pid, initiator, gen) {
    this.pid = pid; this.initiator = initiator; this.gen = gen || 0;
    this.pending = []; this.haveRemote = false; this.tr = null; this.remote = { audio: null, video: null, screen: null };
    this.q = 3; this.level = 0; this.alvl = 0; this.pl = 0; this.pr = 0; this.outLoss = 0;
    this.lastRecover = 0; this.fails = 0; this.closed = false;
    const pc = this.pc = new RTCPeerConnection({ iceServers: S.ice || [], bundlePolicy: 'max-bundle' });
    pc.onicecandidate = e => { if (e.candidate && !this.closed) sig(pid, { type: 'ice', gen: this.gen, c: e.candidate.toJSON() }); };
    pc.onconnectionstatechange = () => this.onState();
    pc.ontrack = () => this.bind();
    if (initiator) {
      this.tr = { audio: pc.addTransceiver('audio', { direction: 'sendrecv' }), video: pc.addTransceiver('video', { direction: 'sendrecv' }), screen: pc.addTransceiver('video', { direction: 'sendrecv' }) };
      this.attachLocal(); this.bind();
    }
    this.timer = setTimeout(() => { if (!this.closed && this.pc.connectionState !== 'connected') this.recover(); }, 15000);
  }
  attachLocal() { ROLES.forEach(k => this.send(k, S.track[k] || null)); }
  async send(kind, track) { const t0 = this.tr && this.tr[kind]; if (!t0 || this.closed) return; try { await t0.sender.replaceTrack(track); } catch (e) { console.warn('[call] replaceTrack', e); } }
  bind() {
    if (!this.tr) return;
    ROLES.forEach(k => { const tr = this.tr[k].receiver.track; if (tr && this.remote[k] !== tr) { this.remote[k] = tr; onRemoteTrack(this.pid, k, tr); } });
  }
  async offer(iceRestart) {
    const pc = this.pc;
    const o = await pc.createOffer(iceRestart ? { iceRestart: true } : undefined);
    await pc.setLocalDescription(o);
    sig(this.pid, { type: 'offer', gen: this.gen, sdp: pc.localDescription.sdp });
  }
  async onOffer(sdp) {
    const pc = this.pc;
    await pc.setRemoteDescription({ type: 'offer', sdp });
    this.haveRemote = true;
    if (!this.tr) {
      const trs = pc.getTransceivers();
      this.tr = { audio: trs[0], video: trs[1], screen: trs[2] };
      trs.slice(0, 3).forEach(x => safe(() => { x.direction = 'sendrecv'; }));
      this.attachLocal(); this.bind();
    }
    await this.flushIce();
    const a = await pc.createAnswer(); await pc.setLocalDescription(a);
    sig(this.pid, { type: 'answer', gen: this.gen, sdp: pc.localDescription.sdp });
  }
  async onAnswer(sdp) { await this.pc.setRemoteDescription({ type: 'answer', sdp }); this.haveRemote = true; await this.flushIce(); }
  async onIce(c) { if (!this.haveRemote) { this.pending.push(c); return; } try { await this.pc.addIceCandidate(c); } catch (e) { /* stale candidate */ } }
  async flushIce() { const p = this.pending; this.pending = []; for (const c of p) { try { await this.pc.addIceCandidate(c); } catch (e) { /* ignore */ } } }
  onState() {
    if (this.closed) return;
    const st = this.pc.connectionState;
    if (st === 'connected') { clearTimeout(this.timer); this.fails = 0; applyBitrates(); refreshAll(); }
    else if (st === 'disconnected') setTimeout(() => { if (!this.closed && this.pc.connectionState !== 'connected') this.recover(); }, 4000);
    else if (st === 'failed') this.recover();
  }
  recover() {
    if (this.closed || Date.now() - this.lastRecover < 4000) return;
    this.lastRecover = Date.now(); this.fails++;
    if (this.initiator) {
      if (this.fails > 3) { rebuildConn(this.pid); return; }
      this.offer(true).catch(e => console.warn('[call] ice restart', e));
    } else sig(this.pid, { type: 'restart', gen: this.gen });
  }
  async sample() {
    let rtt = null, lost = 0, recv = 0, outLoss = 0;
    const rep = await this.pc.getStats();
    rep.forEach(r => {
      if (r.type === 'candidate-pair' && (r.nominated || r.state === 'succeeded') && typeof r.currentRoundTripTime === 'number') rtt = r.currentRoundTripTime * 1000;
      if (r.type === 'inbound-rtp' && !r.isRemote) { lost += Math.max(0, r.packetsLost || 0); recv += r.packetsReceived || 0; if (r.kind === 'audio' && typeof r.audioLevel === 'number') this.alvl = r.audioLevel; }
      if (r.type === 'remote-inbound-rtp' && typeof r.fractionLost === 'number') outLoss = Math.max(outLoss, r.fractionLost);
    });
    const dl = lost - this.pl, dr = recv - this.pr; this.pl = lost; this.pr = recv;
    const ratio = (dl + dr) > 0 ? Math.max(0, dl) / (dl + dr) : 0;
    this.outLoss = outLoss;
    this.q = (rtt > 400 || ratio > 0.1) ? 0 : (rtt > 200 || ratio > 0.04) ? 1 : (rtt > 100 || ratio > 0.015) ? 2 : 3;
  }
  close() {
    this.closed = true; clearTimeout(this.timer);
    safe(() => { this.pc.onicecandidate = this.pc.onconnectionstatechange = this.pc.ontrack = null; this.pc.close(); });
    removeRemoteMedia(this.pid);
  }
}
function connectTo(pid) {
  if (S.conns.has(pid)) S.conns.get(pid).close();
  S.gen[pid] = (S.gen[pid] || 0) + 1;
  const c = new Conn(pid, true, S.gen[pid]);
  S.conns.set(pid, c);
  c.offer().catch(e => console.warn('[call] offer', e));
}
function rebuildConn(pid) { if (S.roster.some(p => p.pid === pid)) { removeRemoteMedia(pid); connectTo(pid); } }
function closeConn(pid) { const c = S.conns.get(pid); if (c) { c.close(); S.conns.delete(pid); } delete S.earlyIce[pid]; }

async function onSignal(from, d) {
  if (!S.inCall || !S.roster.some(p => p.pid === from)) return;
  let c = S.conns.get(from);
  switch (d.type) {
    case 'offer': {
      if (c && c.initiator) {
        if (S.pid < from) return;             // glare: the lower id keeps being the offerer
        c.close(); S.conns.delete(from); c = null;
      } else if (c && (d.gen || 0) > c.gen) { c.close(); S.conns.delete(from); c = null; }
      if (!c) { c = new Conn(from, false, d.gen || 0); S.conns.set(from, c); }
      await c.onOffer(d.sdp);
      (S.earlyIce[from] || []).forEach(x => c.onIce(x)); delete S.earlyIce[from];
      break;
    }
    case 'answer': if (c && c.initiator && (d.gen || 0) === c.gen) await c.onAnswer(d.sdp); break;
    case 'ice':
      if (!c) { (S.earlyIce[from] = S.earlyIce[from] || []).push(d.c); }
      else if ((d.gen || 0) === c.gen) c.onIce(d.c);
      break;
    case 'restart': if (c && c.initiator && (d.gen || 0) === c.gen) c.offer(true).catch(() => {}); break;
  }
}

/* ---------- remote media plumbing ---------- */
function onRemoteTrack(pid, kind, track) {
  if (kind === 'audio') {
    const box = $('#elxc-audio'); if (!box) return;
    let a = $('audio[data-pid="' + pid + '"]', box);
    if (!a) { a = h('audio'); a.autoplay = true; a.dataset.pid = pid; box.appendChild(a); }
    a.srcObject = new MediaStream([track]); applySink(a);
    const pr = a.play();
    if (pr && pr.catch) pr.catch(() => { const un = () => { playEl(a); document.removeEventListener('pointerdown', un); }; document.addEventListener('pointerdown', un); });
  } else {
    const tl = S.tiles.get(pid + ':' + (kind === 'video' ? 'cam' : 'screen'));
    if (tl) attachTileVideo(tl);
  }
}
function removeRemoteMedia(pid) {
  const box = $('#elxc-audio'); const a = box && $('audio[data-pid="' + pid + '"]', box); if (a) { a.srcObject = null; a.remove(); }
  ['cam', 'screen'].forEach(k => { const tl = S.tiles.get(pid + ':' + k); if (tl) { tl.video.srcObject = null; tl.el.remove(); S.tiles.delete(pid + ':' + k); } });
  S.stageSig = '';
}

/* ---------- bitrate / quality adaptation ---------- */
function applyBitrates() {
  const n = Math.max(1, S.conns.size), q = Q[effQuality()];
  let cam = clamp(q.total / n, 70000, q.v), scr = clamp(q.total * 1.2 / n, 150000, q.s), scale = n >= 5 ? 2 : (n >= 3 ? 1.5 : 1);
  if (S.degrade) { cam *= 0.5; scr *= 0.6; scale = Math.max(scale, 2); }
  S.conns.forEach(c => {
    if (!c.tr) return;
    setEnc(c.tr.video.sender, { maxBitrate: Math.round(cam), maxFramerate: q.fps, scaleResolutionDownBy: scale });
    setEnc(c.tr.screen.sender, { maxBitrate: Math.round(scr), maxFramerate: q.sfps });
    setEnc(c.tr.audio.sender, { maxBitrate: 32000 });
  });
}
async function setEnc(sender, o) {
  try {
    const p = sender.getParameters();
    if (!p.encodings || !p.encodings.length) return;
    Object.assign(p.encodings[0], o); await sender.setParameters(p);
  } catch (e) { /* not supported / not ready yet */ }
}

/* ===================================================================
   Event long-poll
   =================================================================== */
async function pollLoop() {
  if (S.polling) return;
  S.polling = true; let fails = 0;
  while (S.pid && S.polling) {
    try {
      const ac = new AbortController(); S.pollAbort = ac;
      const j = await api('events?pid=' + encodeURIComponent(S.pid) + '&since=' + S.since + '&wait=20', undefined, { signal: ac.signal });
      if (!S.polling || !S.pid) break;
      if (j._status === 410 || j.gone) { handleGone(); break; }
      if (!j.ok) throw new Error(j.msg || 'poll');
      fails = 0; setNet(true);
      for (const ev of j.events || []) { S.since = Math.max(S.since, ev.seq); try { await handleEvent(ev); } catch (e) { console.error('[call] event', e); } }
    } catch (e) {
      if (!S.polling) break;
      fails++; setNet(false); await sleep(Math.min(5000, 400 * fails));
      if (fails > 45) { endLocal(t('conn_lost')); break; }
    }
  }
  S.polling = false;
}
function setNet(ok) { if (S.netOk === ok) return; S.netOk = ok; if (!ok) toast(t('reconnecting'), 'err', 2500); refreshAll(); }

async function handleEvent(ev) {
  switch (ev.t) {
    case 'roster': onRoster(ev); break;
    case 'signal': await onSignal(ev.from, ev.data); break;
    case 'chat': onChat(ev); break;
    case 'react': flyReaction(ev); break;
    case 'force': onForce(ev.what); break;
    case 'ask': onAsk(ev); break;
    case 'admitted': onAdmitted(ev); break;
    case 'denied': endLocal(t('denied')); break;
    case 'kicked': endLocal(t('kicked')); break;
    case 'ended': endLocal(t('ended')); break;
    case 'replaced': endLocal(t('replaced')); break;
  }
}
function onRoster(ev) {
  if (!S.inCall) return;
  const prev = new Map(S.roster.map(p => [p.pid, p]));
  S.roster = ev.list || []; S.room = ev.room || S.room;
  if (ev.waiting_list) S.waitingList = ev.waiting_list;
  const cur = new Set(S.roster.map(p => p.pid));
  S.roster.forEach(p => {
    if (p.pid === S.pid) return;
    const o = prev.get(p.pid);
    if (!o) { if (S.rosterInit) toast(t('joined', { name: p.name })); }
    else if (p.hand && !o.hand) toast(t('hand_up', { name: p.name }));
  });
  prev.forEach((p, pid) => { if (!cur.has(pid) && pid !== S.pid) { closeConn(pid); toast(t('left', { name: p.name })); if (S.pinned && S.pinned.indexOf(pid) === 0) S.pinned = null; } });
  applyBitrates(); refreshAll();
}
function onForce(what) {
  if (what === 'mic') { if (S.track.audio) S.track.audio.enabled = false; S.local.mic = false; toast(t('host_muted'), '', 5000); }
  else if (what === 'cam') { stopLocal('video'); S.local.cam = false; toast(t('host_camoff'), '', 5000); }
  else if (what === 'screen') { stopLocal('screen'); S.local.screen = false; toast(t('host_stopshare'), '', 5000); }
  else if (what === 'hand') { S.local.hand = false; toast(t('host_handdown')); }
  refreshAll(); pushState();
}
function onAsk(ev) {
  if (document.hidden) sysNotify(t('meeting'), ev.what === 'cam' ? t('ask_cam_msg', { name: ev.from }) : t('ask_mic_msg', { name: ev.from }), { tag: 'elxc-ask', sticky: true });
  if (ev.what === 'cam') toast(t('ask_cam_msg', { name: ev.from }), '', 14000, [{ label: t('turn_on'), fn: () => setCam(true) }]);
  else toast(t('ask_mic_msg', { name: ev.from }), '', 14000, [{ label: t('turn_on'), fn: () => setMic(true) }]);
  ring();
}

/* ===================================================================
   Background loops: stats (network quality, auto-adapt) + audio levels
   =================================================================== */
let statsT = 0, levelT = 0, timerT = 0, goodRun = 0, badRun = 0;
function startLoops() {
  stopLoops();
  statsT = setInterval(async () => {
    let tot = 0, n = 0;
    for (const c of S.conns.values()) { try { await c.sample(); tot += c.outLoss; n++; } catch (e) { /* closed */ } }
    if (S.quality === 'auto' && n) {
      const avg = tot / n;
      if (avg > 0.08) { badRun++; goodRun = 0; } else if (avg < 0.02) { goodRun++; badRun = 0; } else { badRun = 0; }
      if (!S.degrade && badRun >= 3) { S.degrade = true; applyBitrates(); }
      else if (S.degrade && goodRun >= 10) { S.degrade = false; applyBitrates(); }
    }
    updateNet();
  }, 2000);
  levelT = setInterval(levelTick, 200);
  timerT = setInterval(() => { const el = $('#elxc-win .timer'); if (el) el.textContent = fmtTime((Date.now() - S.joinedAt) / 1000); }, 1000);
}
function stopLoops() { clearInterval(statsT); clearInterval(levelT); clearInterval(timerT); }
let spkSince = 0, spkCand = null;
function levelTick() {
  const lv = {};
  S.conns.forEach((c, pid) => {
    let v = 0;
    safe(() => { const r = c.tr && c.tr.audio.receiver; const ss = r && r.getSynchronizationSources ? r.getSynchronizationSources() : []; v = ss.length ? (ss[0].audioLevel || 0) : c.alvl; });
    c.level = c.level * 0.55 + v * 0.45;
    const p = S.roster.find(x => x.pid === pid);
    lv[pid] = (p && p.mic) ? c.level : 0;
  });
  lv[S.pid] = localLevel();
  let best = null, bv = 0.035;
  Object.keys(lv).forEach(k => { if (lv[k] > bv) { bv = lv[k]; best = k; } });
  if (best && best !== S.speaker) {
    if (spkCand !== best) { spkCand = best; spkSince = Date.now(); }
    else if (Date.now() - spkSince > 700) { S.speaker = best; S.stageSig = ''; updateStage(); }
  } else spkCand = null;
  updateLevels(lv);
}

/* Host/creator joins immediately (no pre-join screen, no waiting room). */
async function quickJoin() {
  if (!S.me) return;
  S.mode = 'full';
  if (canMedia()) {
    try { replaceLocal('audio', await acquireMic()); S.track.audio.enabled = true; S.local.mic = true; startMeter(); } catch (e) { if (e && e.name !== 'NotFoundError') mediaError(e); }
    if (canVideo()) { try { replaceLocal('video', await acquireCam()); S.local.cam = true; } catch (e) { if (e && e.name !== 'NotFoundError' && e.name !== 'NotAllowedError') mediaError(e); } }
  } else S.listener = true;
  await joinFlow();
}

/* ===================================================================
   In-call window (full / mini)
   =================================================================== */
let WIN = null, stageRO = null, MENU = null;
const selfInfo = () => ({ pid: S.pid, name: (S.me && S.me.name) || '?', role: (S.me && S.me.role) || 'member', host: !!(S.room && S.me && S.room.host_uid === S.me.uid), mic: S.local.mic, cam: S.local.cam, screen: S.local.screen, hand: S.local.hand });
const infoOf = pid => pid === S.pid ? selfInfo() : S.roster.find(x => x.pid === pid);

function buildWindow() {
  if (WIN) WIN.remove();
  WIN = h('div', 'elxc-win full'); WIN.id = 'elxc-win'; WIN.hidden = true;
  const cb = (a, icon, tt, cls) => '<button type="button" class="elxc-cb ' + (cls || '') + '" data-a="' + a + '" data-tt="' + tt + '">' + ic(icon, 22) + '<i class="bdg" hidden></i></button>';
  WIN.innerHTML =
    '<div class="elxc-top"><div class="elxc-ttl"><b class="ttl"></b><span class="timer">0:00</span><span class="chip lock" hidden>' + ic('lock', 13) + '</span><span class="chip net" id="elxc-net"></span></div>' +
    '<div class="elxc-top-r"><button type="button" class="elxc-ibtn" data-a="layout"></button><button type="button" class="elxc-ibtn" data-a="mini" data-tt="minimize">' + ic('min', 18) + '</button><button type="button" class="elxc-ibtn" data-a="fs" data-tt="fullscreen">' + ic('max', 18) + '</button></div></div>' +
    '<div class="elxc-body"><div class="elxc-stage" id="elxc-stage"></div>' +
    '<aside class="elxc-side" hidden><div class="elxc-tabs">' +
    '<button type="button" data-p="people"><span data-t="people"></span><em class="cnt"></em></button>' +
    '<button type="button" data-p="chat"><span data-t="chat"></span><em class="cnt unread" hidden></em></button>' +
    '<button type="button" data-p="host" hidden><span data-t="host_tools"></span></button>' +
    '<button type="button" class="elxc-ibtn x" data-a="side-close">' + ic('x', 18) + '</button></div>' +
    '<div class="elxc-pane" data-pane="people"></div>' +
    '<div class="elxc-pane" data-pane="chat"><div class="elxc-msgs"></div><form class="elxc-send"><input class="elxc-in" maxlength="1000" autocomplete="off" data-ph="msg_ph"><button class="elxc-ibtn pri" type="submit">' + ic('send', 18) + '</button></form></div>' +
    '<div class="elxc-pane" data-pane="host"></div></aside></div>' +
    '<div class="elxc-bar"><div class="elxc-bar-c">' +
    '<span class="elxc-split">' + cb('mic', 'mic', 'mic_on', 'm-mic') + '<button type="button" class="elxc-caret" data-a="dev-menu" data-tt="settings">' + ic('caret', 14) + '</button></span>' +
    '<span class="elxc-split">' + cb('cam', 'video', 'cam_on_t', 'm-cam') + '<button type="button" class="elxc-caret" data-a="dev-menu" data-tt="settings">' + ic('caret', 14) + '</button></span>' +
    cb('screen', 'screen', 'share_screen', 'm-screen') +
    '<button type="button" class="elxc-cb hide-sm m-hand" data-a="hand" data-tt="raise_hand"><span class="em">✋</span></button>' +
    '<button type="button" class="elxc-cb hide-sm" data-a="react" data-tt="react">' + ic('smile', 22) + '</button>' +
    cb('chat', 'chat', 'chat', 'm-chat') + cb('people', 'users', 'people', 'm-people') + cb('host', 'shield', 'host_tools', 'm-host') +
    cb('more', 'more', 'settings', 'm-more') +
    '<button type="button" class="elxc-cb leave" data-a="leave" data-tt="leave">' + ic('phone', 22) + '</button></div></div>' +
    '<div class="elxc-mini-ctl">' + cb('mic', 'mic', 'mic_on', 'm-mic') + cb('cam', 'video', 'cam_on_t', 'm-cam') + cb('expand', 'max', 'expand', '') +
    '<button type="button" class="elxc-cb leave" data-a="leave" data-tt="leave">' + ic('phone', 20) + '</button></div>' +
    '<div class="elxc-hint"></div>';
  ROOT.appendChild(WIN);
  applyI18n(WIN);
  $('.elxc-hint', WIN).textContent = t('work_hint');
  WIN.addEventListener('click', onWinClick);
  $('.elxc-send', WIN).addEventListener('submit', e => { e.preventDefault(); const i = $('input', e.target); const v = i.value.trim(); if (!v) return; i.value = ''; sendChat(v); });
  $$('.elxc-tabs [data-p]', WIN).forEach(b => b.onclick = () => openSide(b.dataset.p));
  if (!(navigator.mediaDevices && navigator.mediaDevices.getDisplayMedia)) $$('[data-a=screen]', WIN).forEach(b => b.hidden = true);
  if (stageRO) stageRO.disconnect();
  if ('ResizeObserver' in window) { let raf = 0; stageRO = new ResizeObserver(() => { cancelAnimationFrame(raf); raf = requestAnimationFrame(() => { S.stageSig = ''; updateStage(); }); }); stageRO.observe($('#elxc-stage', WIN)); }
  enableDrag();
  $('.elxc-ttl .ttl', WIN).textContent = (S.room && S.room.title) || t('meeting');
  const hostBtn = $('.m-host', WIN); hostBtn.hidden = !isHost(); $('[data-p=host]', WIN).hidden = !isHost();
  S.hostSig = ''; S.waitSeen = new Set();
}
function showWindow() { WIN.hidden = false; document.body.classList.add('elxc-incall'); setMode('full'); }
function hideWindow() { closeMenu(); if (WIN) { WIN.remove(); WIN = null; } if (stageRO) { stageRO.disconnect(); stageRO = null; } document.body.classList.remove('elxc-incall', 'elxc-mini-on'); }

function setMode(m) {
  if (!WIN) return;
  S.mode = m; S.stageSig = '';
  WIN.classList.toggle('mini', m === 'mini'); WIN.classList.toggle('full', m !== 'mini');
  document.body.classList.toggle('elxc-mini-on', m === 'mini');
  if (m === 'mini') { closeSide(); if (document.fullscreenElement) safe(() => document.exitFullscreen()); restoreMiniPos(); const hint = $('.elxc-hint', WIN); hint.classList.add('show'); setTimeout(() => hint.classList.remove('show'), 3200); }
  else { WIN.style.left = WIN.style.top = ''; WIN.style.right = WIN.style.bottom = ''; }
  refreshAll();
}

function onWinClick(e) {
  const b = e.target.closest('[data-a]'); if (!b) return;
  const a = b.dataset.a;
  switch (a) {
    case 'mic': setMic(!S.local.mic); break;
    case 'cam': setCam(!S.local.cam); break;
    case 'screen': setScreen(!S.local.screen); break;
    case 'hand': toggleHand(); break;
    case 'react': openMenu(b, REACTION_LIST.map(em => ({ html: reactBtn(em) })), { row: true }); break;
    case 'chat': S.side === 'chat' ? closeSide() : openSide('chat'); break;
    case 'people': S.side === 'people' ? closeSide() : openSide('people'); break;
    case 'host': S.side === 'host' ? closeSide() : openSide('host'); break;
    case 'side-close': closeSide(); break;
    case 'mini': setMode('mini'); break;
    case 'expand': setMode('full'); break;
    case 'fs': toggleFullscreen(); break;
    case 'layout': cycleLayout(); break;
    case 'dev-menu': openDeviceMenu(b); break;
    case 'more': openMoreMenu(b); break;
    case 'leave': onLeave(b); break;
  }
}
const REACTION_LIST = ['👍', '👏', '❤️', '😂', '😮', '🎉', '🙏', '👋'];
function reactBtn(em) { const b = h('button', 'elxc-em'); b.type = 'button'; b.textContent = em; b.onclick = () => { closeMenu(); api('react', { pid: S.pid, emoji: em }); }; return b; }
function onLeave(anchor) {
  if (isHost()) openMenu(anchor, [{ label: t('leave'), icon: 'phone', fn: () => leaveCall(false) }, { label: t('end_all'), icon: 'x', danger: true, fn: () => { if (confirm(t('confirm_end'))) leaveCall(true); } }], { up: true });
  else leaveCall(false);
}
function toggleFullscreen() { if (document.fullscreenElement) document.exitFullscreen(); else if (ROOT.requestFullscreen) ROOT.requestFullscreen().catch(() => {}); }
function cycleLayout() { S.layout = S.layout === 'auto' ? 'grid' : S.layout === 'grid' ? 'speaker' : 'auto'; S.stageSig = ''; refreshAll(); }
async function togglePip() {
  try {
    if (document.pictureInPictureElement) { await document.exitPictureInPicture(); return; }
    const v = $('.elxc-tile.main video', WIN) || $$('.elxc-tile video', WIN).find(x => x.srcObject && x.style.display !== 'none');
    if (v && v.requestPictureInPicture) await v.requestPictureInPicture();
  } catch (e) { /* not available */ }
}

/* ---------- popup menu ---------- */
function closeMenu() { if (MENU) { MENU.remove(); MENU = null; document.removeEventListener('pointerdown', menuOutside, true); } }
function menuOutside(e) { if (MENU && !MENU.contains(e.target) && !e.target.closest('[data-a=react],[data-a=more],[data-a=dev-menu],[data-a=leave],.elxc-tb,.elxc-pm')) closeMenu(); else if (MENU && !MENU.contains(e.target)) closeMenu(); }
function openMenu(anchor, items, opts) {
  opts = opts || {}; closeMenu();
  const m = h('div', 'elxc-menu' + (opts.row ? ' row' : '') + (opts.wide ? ' wide' : ''));
  items.forEach(it => {
    if (it.sep) { m.appendChild(h('div', 'elxc-msep')); return; }
    if (it.html) { m.appendChild(it.html); return; }
    const b = h('button', 'elxc-mi' + (it.danger ? ' danger' : '')); b.type = 'button';
    b.innerHTML = (it.icon ? ic(it.icon, 16) : '<i class="sp"></i>'); const sp = h('span'); sp.textContent = it.label; b.appendChild(sp);
    if (it.checked) b.insertAdjacentHTML('beforeend', ic('check', 14));
    b.onclick = () => { closeMenu(); safe(it.fn); };
    m.appendChild(b);
  });
  ROOT.appendChild(m); MENU = m;
  const r = anchor.getBoundingClientRect(), mw = m.offsetWidth, mh = m.offsetHeight, vw = innerWidth, vh = innerHeight;
  let left = r.left + r.width / 2 - mw / 2; left = clamp(left, 8, vw - mw - 8);
  let top = opts.up ? r.top - mh - 10 : r.bottom + 6; if (top < 8) top = r.bottom + 6; if (top + mh > vh - 8) top = Math.max(8, r.top - mh - 10);
  m.style.left = left + 'px'; m.style.top = top + 'px';
  setTimeout(() => document.addEventListener('pointerdown', menuOutside, true), 0);
}
function openDeviceMenu(anchor) {
  const f = h('div', 'elxc-form compact');
  f.innerHTML =
    '<label class="elxc-f"><span data-t="mic"></span><select class="elxc-in" data-dev="mic"></select></label>' +
    '<label class="elxc-f"><span data-t="cam"></span><select class="elxc-in" data-dev="cam"></select></label>' +
    '<label class="elxc-f"><span data-t="spk"></span><select class="elxc-in" data-dev="spk"></select></label>' +
    '<label class="elxc-f"><span data-t="quality"></span><select class="elxc-in" id="elxc-m-q">' + qualityOptions(true) + '</select></label>';
  const mir = switchRow(t('mirror'), S.mirror); f.appendChild(mir.row);
  $('select[data-dev=mic]', f).onchange = e => changeMic(e.target.value);
  $('select[data-dev=cam]', f).onchange = e => changeCam(e.target.value);
  $('select[data-dev=spk]', f).onchange = e => changeSpk(e.target.value);
  const q = $('#elxc-m-q', f); q.value = S.quality; q.onchange = () => changeQuality(q.value);
  mir.input.onchange = () => { S.mirror = mir.input.checked; savePrefs(); refreshAll(); };
  applyI18n(f);
  openMenu(anchor, [{ html: f }], { up: true, wide: true });
  refreshDevices();
}
function openMoreMenu(anchor) {
  const items = [];
  const small = innerWidth < 760;
  if (small) {
    items.push({ label: S.local.hand ? t('lower_hand') : t('raise_hand'), icon: 'hand', fn: toggleHand });
    items.push({ label: t('react'), icon: 'smile', fn: () => setTimeout(() => openMenu(anchor, REACTION_LIST.map(em => ({ html: reactBtn(em) })), { row: true, up: true }), 0) });
  }
  if (canMedia() && !S.listener) items.push({ label: t('flip'), icon: 'flip', fn: flipCamera });
  items.push({ label: S.layout === 'auto' ? t('layout_auto') : S.layout === 'grid' ? t('layout_grid') : t('layout_speaker'), icon: S.layout === 'grid' ? 'grid' : 'speaker', fn: cycleLayout });
  if (document.pictureInPictureEnabled) items.push({ label: t('pip'), icon: 'pip', fn: togglePip });
  items.push({ label: t('fullscreen'), icon: 'max', fn: toggleFullscreen });
  items.push({ label: t('minimize'), icon: 'min', fn: () => setMode('mini') });
  items.push({ label: t('settings'), icon: 'sliders', fn: () => setTimeout(() => openDeviceMenu(anchor), 0) });
  openMenu(anchor, items, { up: true });
}

/* ---------- side panel ---------- */
function openSide(p) {
  S.side = p; const side = $('.elxc-side', WIN); side.hidden = false; WIN.classList.add('side-open');
  $$('.elxc-tabs [data-p]', WIN).forEach(b => b.classList.toggle('on', b.dataset.p === p));
  $$('.elxc-pane', WIN).forEach(x => x.hidden = x.dataset.pane !== p);
  if (p === 'chat') { S.unread = 0; renderChat(); setTimeout(() => { const i = $('.elxc-send input', WIN); i && i.focus(); }, 50); }
  S.hostSig = ''; refreshAll();
}
function closeSide() { S.side = null; if (!WIN) return; $('.elxc-side', WIN).hidden = true; WIN.classList.remove('side-open'); refreshAll(); }

/* ---------- toolbar / header state ---------- */
function setBtn(sel, o) {
  $$(sel, WIN).forEach(b => {
    if (o.icon) { const svg = $('svg', b); if (svg) svg.outerHTML = ic(o.icon, b.closest('.elxc-mini-ctl') ? 20 : 22); }
    b.classList.toggle('off', !!o.off); b.classList.toggle('on', !!o.on); b.disabled = !!o.disabled;
    if (o.tt) { b.title = o.tt; b.setAttribute('aria-label', o.tt); }
    const bd = $('.bdg', b); if (bd && o.badge !== undefined) { bd.hidden = !o.badge; bd.textContent = o.badge || ''; }
  });
}
function updateBar() {
  const noMedia = S.listener || !canMedia();
  setBtn('.m-mic', { icon: S.local.mic ? 'mic' : 'micoff', off: !S.local.mic, disabled: noMedia, tt: S.local.mic ? t('mic_on') : t('mic_off') });
  setBtn('.m-cam', { icon: S.local.cam ? 'video' : 'videooff', off: !S.local.cam, disabled: noMedia, tt: S.local.cam ? t('cam_on_t') : t('cam_off_t') });
  setBtn('.m-screen', { on: S.local.screen, disabled: noMedia, tt: S.local.screen ? t('stop_share') : t('share_screen') });
  setBtn('.m-hand', { on: S.local.hand, tt: S.local.hand ? t('lower_hand') : t('raise_hand') });
  setBtn('.m-chat', { on: S.side === 'chat', badge: S.unread > 0 ? String(Math.min(S.unread, 99)) : '' });
  setBtn('.m-people', { on: S.side === 'people', badge: S.waitingList.length && isHost() ? String(S.waitingList.length) : '' });
  setBtn('.m-host', { on: S.side === 'host' });
  const lb = $('.elxc-top-r [data-a=layout]', WIN);
  lb.innerHTML = ic(S.layout === 'grid' ? 'grid' : 'speaker', 18); lb.title = S.layout === 'auto' ? t('layout_auto') : S.layout === 'grid' ? t('layout_grid') : t('layout_speaker');
  const un = $('.cnt.unread', WIN); un.hidden = !(S.unread > 0); un.textContent = S.unread;
  $('.elxc-tabs [data-p=people] .cnt', WIN).textContent = S.roster.length;
}
function updateTop() {
  const r = S.room || {};
  $('.elxc-ttl .ttl', WIN).textContent = r.title || t('meeting');
  const lock = $('.chip.lock', WIN); lock.hidden = !r.locked; lock.title = t('lock');
  if (isHost()) {
    S.waitingList.forEach(w => {
      if (S.waitSeen.has(w.pid)) return; S.waitSeen.add(w.pid);
      if (document.hidden) sysNotify(w.name, t('waiting'), { tag: 'elxc-wait-' + w.pid, sticky: true });
      toast(w.name + ' — ' + t('waiting'), '', 15000, [{ label: t('admit'), fn: () => hostAct('admit', { target: w.pid }) }, { label: t('deny'), fn: () => hostAct('deny', { target: w.pid }) }]);
      ring();
    });
  }
}
function updateNet() {
  const el = $('#elxc-net'); if (!el) return;
  let worst = 3; S.conns.forEach(c => { if (c.pc.connectionState === 'connected') worst = Math.min(worst, c.q); });
  const ok = S.netOk;
  const bars = ok ? worst + 1 : 0;
  el.innerHTML = '<i class="bars b' + bars + '"><s></s><s></s><s></s><s></s></i>';
  el.title = !ok ? t('reconnecting') : (worst <= 1 ? t('network_poor') : t('network_ok'));
  el.classList.toggle('bad', !ok || worst <= 1);
  S.conns.forEach((c, pid) => { const tl = S.tiles.get(pid + ':cam'); if (tl) tl.sig = ''; });
  updateStageBadges();
}

/* ---------- central refresh ---------- */
function refreshAll() {
  if (S.cbPre) safe(S.cbPre);
  if (!S.inCall || !WIN) return;
  updateBar(); updateTop(); updateStage(); renderPeople(); renderHostPane();
}

/* ===================================================================
   Stage: tiles + layouts
   =================================================================== */
function stageList() {
  const list = [];
  const ordered = S.roster.slice().sort((a, b) => (a.pid === S.pid) - (b.pid === S.pid));
  ordered.forEach(p => {
    list.push({ key: p.pid + ':cam', pid: p.pid, kind: 'cam' });
    const scr = p.pid === S.pid ? S.local.screen : p.screen;
    if (scr) list.push({ key: p.pid + ':screen', pid: p.pid, kind: 'screen' });
  });
  if (!list.some(x => x.pid === S.pid)) list.push({ key: S.pid + ':cam', pid: S.pid, kind: 'cam' });
  return list;
}
function effLayout(list) {
  if (S.mode === 'mini') return 'speaker';
  if (S.layout !== 'auto') return S.layout;
  return (S.pinned || (S.room && S.room.spotlight) || list.some(x => x.kind === 'screen')) ? 'speaker' : 'grid';
}
function pickMain(list) {
  const has = k => list.some(x => x.key === k);
  if (S.pinned && has(S.pinned)) return S.pinned;
  const sp = S.room && S.room.spotlight; if (sp && has(sp + ':cam')) return sp + ':cam';
  const scr = list.find(x => x.kind === 'screen' && x.pid !== S.pid) || list.find(x => x.kind === 'screen'); if (scr) return scr.key;
  if (S.speaker && S.speaker !== S.pid && has(S.speaker + ':cam')) return S.speaker + ':cam';
  const rem = list.find(x => x.kind === 'cam' && x.pid !== S.pid);
  return rem ? rem.key : S.pid + ':cam';
}
function updateStage() {
  if (!WIN || !S.inCall) return;
  const list = stageList(), layout = effLayout(list), main = pickMain(list);
  const keys = new Set(list.map(x => x.key));
  S.tiles.forEach((tl, k) => { if (!keys.has(k)) { tl.video.srcObject = null; tl.el.remove(); S.tiles.delete(k); S.stageSig = ''; } });
  list.forEach(ensureTile);
  const sig = layout + '|' + main + '|' + S.mode + '|' + list.map(x => x.key).join(',');
  if (sig !== S.stageSig) { S.stageSig = sig; layoutStage(list, layout, main); }
  S.tiles.forEach(updateTile);
}
function layoutStage(list, layout, main) {
  const stage = $('#elxc-stage', WIN);
  stage.className = 'elxc-stage ' + layout;
  const tiles = list.map(x => S.tiles.get(x.key));
  tiles.forEach(tl => tl.el.classList.remove('main', 'pip'));
  const frag = document.createDocumentFragment();
  if (layout === 'grid') {
    const g = h('div', 'elxc-grid'), n = tiles.length;
    const portrait = stage.clientHeight > stage.clientWidth;
    let cols = n <= 1 ? 1 : n <= 4 ? 2 : n <= 9 ? 3 : 4;
    if (portrait) cols = n <= 2 ? 1 : n <= 6 ? 2 : 3;
    const pip = n === 2 && list.every(x => x.kind === 'cam');
    if (pip) { g.classList.add('pipmode'); cols = 1; const me = S.tiles.get(S.pid + ':cam'); if (me) me.el.classList.add('pip'); }
    g.style.setProperty('--cols', cols);
    tiles.forEach(tl => g.appendChild(tl.el));
    frag.appendChild(g);
  } else {
    const mt = S.tiles.get(main) || tiles[0];
    const mw = h('div', 'elxc-mainwrap'), strip = h('div', 'elxc-strip');
    mt.el.classList.add('main'); mw.appendChild(mt.el);
    tiles.forEach(tl => { if (tl !== mt) strip.appendChild(tl.el); });
    frag.appendChild(mw); if (strip.children.length) frag.appendChild(strip);
  }
  const fly = $('.elxc-flies', stage);
  stage.replaceChildren(frag);
  stage.appendChild(fly || h('div', 'elxc-flies'));
  tiles.forEach(tl => { playEl(tl.video); });
}
function ensureTile(x) {
  let tl = S.tiles.get(x.key); if (tl) return tl;
  const el = h('div', 'elxc-tile ' + x.kind); el.dataset.key = x.key;
  el.innerHTML = '<video playsinline muted autoplay></video><div class="elxc-av"><span></span></div><div class="elxc-tname"></div><div class="elxc-tbadges"></div>' +
    '<div class="elxc-tact"><button type="button" class="elxc-tb" data-ta="pin">' + ic('pin', 15) + '</button><button type="button" class="elxc-tb" data-ta="menu">' + ic('more', 15) + '</button></div>';
  tl = { key: x.key, pid: x.pid, kind: x.kind, el, video: $('video', el), av: $('.elxc-av', el), name: $('.elxc-tname', el), badges: $('.elxc-tbadges', el), sig: '', nm: '' };
  el.addEventListener('click', e => {
    const b = e.target.closest('[data-ta]'); if (!b) return;
    if (b.dataset.ta === 'pin') togglePin(x.key); else openMenu(b, peerMenuItems(x.pid, x.kind));
  });
  el.addEventListener('dblclick', e => { if (!e.target.closest('.elxc-tact')) togglePin(x.key); });
  S.tiles.set(x.key, tl); attachTileVideo(tl); return tl;
}
function togglePin(key) { S.pinned = S.pinned === key ? null : key; S.stageSig = ''; refreshAll(); }
function attachTileVideo(tl) {
  let track = null;
  if (tl.pid === S.pid) track = tl.kind === 'cam' ? S.track.video : S.track.screen;
  else { const c = S.conns.get(tl.pid); track = c && c.remote[tl.kind === 'cam' ? 'video' : 'screen']; }
  const cur = tl.video.srcObject && tl.video.srcObject.getVideoTracks()[0];
  if (track && cur !== track) { tl.video.srcObject = new MediaStream([track]); playEl(tl.video); }
  else if (!track && cur) tl.video.srcObject = null;
}
function updateTile(tl) {
  const p = infoOf(tl.pid); if (!p) return;
  const self = tl.pid === S.pid;
  attachTileVideo(tl);
  const on = tl.kind === 'cam' ? p.cam : (self ? S.local.screen : p.screen);
  const show = !!(on && tl.video.srcObject);
  tl.video.style.display = show ? '' : 'none';
  tl.av.style.display = (tl.kind === 'cam' && !show) ? '' : 'none';
  tl.el.classList.toggle('mirror', self && tl.kind === 'cam' && S.mirror && S.facing === 'user');
  const nm = tl.kind === 'screen' ? (self ? t('your_screen') : t('presenting', { name: p.name })) : (p.name + (self ? ' (' + t('you') + ')' : ''));
  if (tl.nm !== nm) { tl.nm = nm; tl.name.textContent = nm; $('span', tl.av).textContent = initials(p.name); tl.av.style.setProperty('--h', hue(p.name)); }
  const c = S.conns.get(tl.pid);
  const sig = [p.mic, p.hand, S.pinned === tl.key, S.room && S.room.spotlight === tl.pid, p.role, p.host, c ? c.q : 'x', tl.kind].join('|');
  if (sig !== tl.sig) {
    tl.sig = sig; let b = '';
    if (tl.kind === 'cam') {
      if (!p.mic) b += '<i class="bd red">' + ic('micoff', 13) + '</i>';
      if (p.hand) b += '<i class="bd amber em">✋</i>';
      if (p.role === 'admin' || p.host) b += '<i class="bd">' + ic('shield', 13) + '</i>';
    }
    if (S.pinned === tl.key || (S.room && S.room.spotlight === tl.pid && tl.kind === 'cam')) b += '<i class="bd">' + ic('pin', 13) + '</i>';
    if (c && tl.kind === 'cam') b += '<i class="bd"><i class="bars b' + (c.q + 1) + '"><s></s><s></s><s></s><s></s></i></i>';
    tl.badges.innerHTML = b;
  }
}
function updateStageBadges() { S.tiles.forEach(updateTile); }
function updateLevels(lv) {
  S.tiles.forEach(tl => {
    if (tl.kind !== 'cam') return;
    const v = lv[tl.pid] || 0, p = infoOf(tl.pid);
    const sp = !!(p && p.mic && v > 0.04);
    tl.el.classList.toggle('speaking', sp);
    tl.el.style.setProperty('--lvl', sp ? clamp(v * 5, 0.15, 1).toFixed(2) : '0');
  });
}

/* ---------- reactions ---------- */
function flyReaction(ev) {
  if (!WIN) return;
  const box = $('.elxc-flies', WIN); if (!box) return;
  const p = infoOf(ev.from);
  const el = h('div', 'elxc-fly'); const e1 = h('b'); e1.textContent = ev.emoji; const n = h('span'); n.textContent = p ? p.name : '';
  el.appendChild(e1); el.appendChild(n); el.style.left = (8 + Math.random() * 78) + '%';
  box.appendChild(el); setTimeout(() => el.remove(), 2600);
}

/* ===================================================================
   People / host controls
   =================================================================== */
function hostAct(action, extra) { return api('host', Object.assign({ pid: S.pid, action }, extra || {})); }
function peerMenuItems(pid, kind) {
  const p = infoOf(pid), self = pid === S.pid, key = pid + ':' + (kind || 'cam'), items = [];
  if (!p) return items;
  items.push({ label: S.pinned === key ? t('unpin') : t('pin'), icon: 'pin', fn: () => togglePin(key) });
  if (isHost()) {
    items.push({ label: (S.room && S.room.spotlight === pid) ? t('unspotlight') : t('spotlight'), icon: 'users', fn: () => hostAct('spotlight', { target: (S.room && S.room.spotlight === pid) ? '' : pid }) });
    if (!self && (isAdmin() || p.role !== 'admin')) {          /* a client host cannot moderate the admin */
      items.push({ sep: true });
      if (p.mic) items.push({ label: t('mute'), icon: 'micoff', fn: () => hostAct('mute', { target: pid }) }); else items.push({ label: t('ask_unmute'), icon: 'mic', fn: () => hostAct('ask', { target: pid, what: 'mic' }) });
      if (p.cam) items.push({ label: t('cam_off'), icon: 'videooff', fn: () => hostAct('cam_off', { target: pid }) }); else items.push({ label: t('ask_cam'), icon: 'video', fn: () => hostAct('ask', { target: pid, what: 'cam' }) });
      if (p.screen) items.push({ label: t('stop_share'), icon: 'screen', fn: () => hostAct('stop_share', { target: pid }) });
      if (p.hand) items.push({ label: t('lower'), icon: 'hand', fn: () => hostAct('lower_hand', { target: pid }) });
      items.push({ sep: true });
      items.push({ label: t('remove'), icon: 'x', danger: true, fn: () => hostAct('kick', { target: pid }) });
    }
  }
  return items;
}
function renderPeople() {
  if (S.side !== 'people' || !WIN) return;
  const pane = $('[data-pane=people]', WIN); pane.innerHTML = '';
  if (isHost() && S.waitingList.length) {
    const hd = h('div', 'elxc-ph'); const sp = h('span'); sp.textContent = t('waiting') + ' (' + S.waitingList.length + ')'; hd.appendChild(sp);
    const all = h('button', 'elxc-btn sm'); all.type = 'button'; all.textContent = t('admit_all'); all.onclick = () => hostAct('admit_all'); hd.appendChild(all); pane.appendChild(hd);
    S.waitingList.forEach(w => {
      const row = h('div', 'elxc-pi'); const av = h('i', 'elxc-av sm'); av.style.setProperty('--h', hue(w.name)); av.textContent = initials(w.name);
      const nm = h('span', 'nm'); nm.textContent = w.name;
      const ok = h('button', 'elxc-btn sm primary'); ok.type = 'button'; ok.textContent = t('admit'); ok.onclick = () => hostAct('admit', { target: w.pid });
      const no = h('button', 'elxc-btn sm ghost'); no.type = 'button'; no.textContent = t('deny'); no.onclick = () => hostAct('deny', { target: w.pid });
      row.appendChild(av); row.appendChild(nm); row.appendChild(ok); row.appendChild(no); pane.appendChild(row);
    });
  }
  const hd2 = h('div', 'elxc-ph'); const s2 = h('span'); s2.textContent = t('in_call') + ' (' + S.roster.length + ')'; hd2.appendChild(s2); pane.appendChild(hd2);
  S.roster.slice().sort((a, b) => (((b.role === 'admin' || b.host) ? 1 : 0) - ((a.role === 'admin' || a.host) ? 1 : 0)) || a.joined - b.joined).forEach(p => {
    const self = p.pid === S.pid, i = self ? selfInfo() : p;
    const row = h('div', 'elxc-pi'); const av = h('i', 'elxc-av sm'); av.style.setProperty('--h', hue(i.name)); av.textContent = initials(i.name);
    const nm = h('span', 'nm'); nm.textContent = i.name + (self ? ' (' + t('you') + ')' : '');
    if (i.role === 'admin' || i.host) { const hb = h('em', 'tag'); hb.textContent = t('host'); nm.appendChild(hb); }
    const st = h('span', 'st'); st.innerHTML = (i.hand ? '<i class="em">✋</i>' : '') + ic(i.mic ? 'mic' : 'micoff', 15) + ic(i.cam ? 'video' : 'videooff', 15) + (i.screen ? ic('screen', 15) : '');
    const mn = h('button', 'elxc-ibtn elxc-pm'); mn.type = 'button'; mn.innerHTML = ic('more', 16); mn.onclick = () => openMenu(mn, peerMenuItems(p.pid, 'cam'));
    row.appendChild(av); row.appendChild(nm); row.appendChild(st); row.appendChild(mn); pane.appendChild(row);
  });
}
function renderHostPane() {
  if (S.side !== 'host' || !WIN || !isHost()) return;
  const r = S.room || {};
  const sig = [r.locked, r.lobby, r.allow_chat, r.allow_screen, r.allow_unmute, r.allow_video, r.max_quality].join('|');
  if (sig === S.hostSig) return; S.hostSig = sig;
  const pane = $('[data-pane=host]', WIN); pane.innerHTML = '';
  const form = h('div', 'elxc-form');
  const mk = (label, key) => { const s = switchRow(label, !!r[key]); s.input.onchange = () => hostAct('options', { options: { [key]: s.input.checked } }); form.appendChild(s.row); };
  mk(t('lock'), 'locked'); mk(t('opt_lobby'), 'lobby'); mk(t('opt_chat'), 'allow_chat'); mk(t('opt_screen'), 'allow_screen'); mk(t('opt_unmute'), 'allow_unmute'); mk(t('opt_video'), 'allow_video');
  const ql = h('label', 'elxc-f', '<span></span><select class="elxc-in">' + qualityOptions(false) + '</select>'); $('span', ql).textContent = t('max_quality');
  const qs = $('select', ql); qs.value = r.max_quality || 'high'; qs.onchange = () => hostAct('options', { options: { max_quality: qs.value } }); form.appendChild(ql);
  const mu = switchRow(t('lock_unmute'), false); form.appendChild(mu.row);
  const ma = h('button', 'elxc-btn block'); ma.type = 'button'; ma.textContent = t('mute_all'); ma.onclick = () => hostAct('mute_all', { lock_unmute: mu.input.checked }); form.appendChild(ma);
  const en = h('button', 'elxc-btn danger block'); en.type = 'button'; en.textContent = t('end_all'); en.onclick = () => { if (confirm(t('confirm_end'))) leaveCall(true); }; form.appendChild(en);
  pane.appendChild(form);
}

/* ===================================================================
   Chat
   =================================================================== */
async function sendChat(text) {
  if (!canChat()) { toast(t('chat_off'), 'err'); return; }
  const r = await api('chat', { pid: S.pid, text });
  if (!r.ok) toast(r.msg === 'chat_disabled' ? t('chat_off') : (r.msg === 'slow_down' ? '…' : t('error')), 'err');
}
function onChat(ev) {
  S.chat.push(ev); if (S.chat.length > 150) S.chat.shift();
  if (document.hidden && ev.from !== S.pid) sysNotify(ev.name, ev.text.length > 120 ? ev.text.slice(0, 120) + '…' : ev.text, { tag: 'elxc-chat', sticky: false });
  if (!WIN) return;
  if (S.side === 'chat') { appendMsg(ev); scrollChat(); }
  else if (ev.from !== S.pid) {
    S.unread++; updateBar();
    if (S.mode === 'mini' || !S.side) toast(ev.name + ': ' + (ev.text.length > 70 ? ev.text.slice(0, 70) + '…' : ev.text), '', 3500);
  }
}
function appendMsg(m) {
  const box = $('.elxc-msgs', WIN); if (!box) return;
  const el = h('div', 'elxc-msg' + (m.from === S.pid ? ' me' : '')); const hd = h('div', 'mh'); const n = h('b'); n.textContent = m.from === S.pid ? t('you') : m.name;
  const tm = h('time'); tm.textContent = fmtClock(m.ts); hd.appendChild(n); hd.appendChild(tm);
  const tx = h('div', 'mt'); tx.textContent = m.text; el.appendChild(hd); el.appendChild(tx); box.appendChild(el);
}
function renderChat() {
  if (!WIN) return;
  const box = $('.elxc-msgs', WIN); box.innerHTML = ''; S.chat.forEach(appendMsg); scrollChat();
  const inp = $('.elxc-send input', WIN); inp.disabled = !canChat(); inp.placeholder = canChat() ? t('msg_ph') : t('chat_off');
}
function scrollChat() { const b = $('.elxc-msgs', WIN); if (b) b.scrollTop = b.scrollHeight; }

/* ===================================================================
   Mini window: drag + position memory
   =================================================================== */
function restoreMiniPos() {
  let p = null; try { p = JSON.parse(sessionStorage.getItem('elxc-mini') || 'null'); } catch (e) { /* ignore */ }
  if (p && typeof p.l === 'number') { WIN.style.left = clamp(p.l, 0, innerWidth - 120) + 'px'; WIN.style.top = clamp(p.t, 0, innerHeight - 100) + 'px'; WIN.style.right = WIN.style.bottom = 'auto'; }
  else { WIN.style.left = WIN.style.top = ''; WIN.style.right = WIN.style.bottom = ''; }
}
function enableDrag() {
  let st = null;
  WIN.addEventListener('pointerdown', e => {
    if (S.mode !== 'mini' || e.target.closest('button')) return;
    const r = WIN.getBoundingClientRect(); st = { x: e.clientX, y: e.clientY, l: r.left, t: r.top };
    WIN.setPointerCapture(e.pointerId); WIN.classList.add('drag');
  });
  WIN.addEventListener('pointermove', e => {
    if (!st) return;
    const l = clamp(st.l + e.clientX - st.x, 0, innerWidth - WIN.offsetWidth), tp = clamp(st.t + e.clientY - st.y, 0, innerHeight - WIN.offsetHeight);
    WIN.style.left = l + 'px'; WIN.style.top = tp + 'px'; WIN.style.right = WIN.style.bottom = 'auto';
  });
  const end = () => { if (!st) return; st = null; WIN.classList.remove('drag'); safe(() => sessionStorage.setItem('elxc-mini', JSON.stringify({ l: parseFloat(WIN.style.left), t: parseFloat(WIN.style.top) }))); };
  WIN.addEventListener('pointerup', end); WIN.addEventListener('pointercancel', end);
  WIN.addEventListener('dblclick', e => { if (S.mode === 'mini' && !e.target.closest('button')) setMode('full'); });
}
window.addEventListener('resize', () => { if (WIN && S.mode === 'mini') restoreMiniPos(); });

/* ---------- keyboard shortcuts (only while the full call window is up) ---------- */
document.addEventListener('keydown', e => {
  if (!S.inCall || S.mode !== 'full' || e.ctrlKey || e.metaKey || e.altKey) return;
  const tg = e.target; if (tg && /^(INPUT|TEXTAREA|SELECT)$/.test(tg.tagName)) { if (e.key === 'Escape') tg.blur(); return; }
  const k = e.key.toLowerCase();
  if (k === 'm') setMic(!S.local.mic); else if (k === 'v') setCam(!S.local.cam); else if (k === 'h') toggleHand();
  else if (k === 'c') (S.side === 'chat' ? closeSide() : openSide('chat')); else if (k === 'p') (S.side === 'people' ? closeSide() : openSide('people'));
  else if (k === 'escape') { if (MENU) closeMenu(); else if (S.side) closeSide(); }
});

/* ===================================================================
   Boot
   =================================================================== */
function init() {
  LANG = readLang();
  buildRoot(); installLauncher(); applyI18n(ROOT);
  setInterval(() => {
    const l = readLang();
    if (l !== LANG) { LANG = l; syncDir(); applyI18n(ROOT); applyI18n(HDRBTN); if (WIN) { applyI18n(WIN); refreshAll(); renderChat(); } }
  }, 1000);
  document.addEventListener('visibilitychange', () => { if (!document.hidden && !S.inCall) scheduleStatus(300); });
  const wantCall = /[?&]call=1/.test(location.search);
  readBackParam();
  pollStatus();
  watchLoop(); keepAlive(); initNotif();
  if (wantCall) setTimeout(openLauncher, 700);
}
if (document.readyState === 'loading') document.addEventListener('DOMContentLoaded', init); else init();

})();
"""

WIDGET_CSS = r"""/* eleXify Byte Box — conference widget. Everything is scoped under .elxc / .elxc-* */
.elxc{--c-bg:#0b1220;--c-s1:#131c2e;--c-s2:#1b2740;--c-s3:#26354f;--c-tx:#e6edf7;--c-mu:#8fa1bd;--c-ac:var(--accent,#3b82f6);--c-red:#ef4444;--c-ok:#22c55e;--c-warn:#f59e0b;
  font-family:inherit;line-height:1.4}
.elxc *,.elxc *::before,.elxc *::after{box-sizing:border-box}
.elxc button{font-family:inherit;cursor:pointer}
.elxc [hidden]{display:none!important}
.elxc:fullscreen{background:var(--c-bg)}

/* header launcher */
.elxc-hdrbtn{display:inline-flex!important;align-items:center;gap:6px;position:relative}
.elxc-hdrbtn .elxc-dot{display:none;width:8px;height:8px;border-radius:50%;background:var(--c-ok);position:absolute;top:3px;inset-inline-end:3px;box-shadow:0 0 0 0 rgba(34,197,94,.7);animation:elxc-pulse 1.8s infinite}
.elxc-hdrbtn.live .elxc-dot{display:block}
.elxc-hdrbtn.live{color:var(--c-ok)}
.elxc-hdrbtn.elxc-off{opacity:.5}
.elxc-hdrbtn.elxc-rejoin{background:rgba(34,197,94,.18)!important;border-color:var(--c-ok)!important;color:var(--c-ok)}
.elxc-ca{margin:16px 0 0;padding-top:12px;border-top:1px solid var(--border-light,#e2e8f0)}
.elxc-ca .elxc-btn{align-self:flex-start}
.elxc-fab{position:fixed;left:16px;bottom:16px;z-index:99980;background:var(--panel,#fff)!important;box-shadow:var(--card-shadow,0 8px 24px rgba(0,0,0,.2))}
@keyframes elxc-pulse{70%{box-shadow:0 0 0 7px rgba(34,197,94,0)}100%{box-shadow:0 0 0 0 rgba(34,197,94,0)}}

/* toasts + invitation */
.elxc-toasts{position:fixed;top:14px;left:50%;transform:translateX(-50%);z-index:100100;display:flex;flex-direction:column;gap:8px;align-items:center;pointer-events:none;width:min(94vw,460px)}
.elxc-toast{pointer-events:auto;display:flex;gap:10px;align-items:center;background:#18243b;color:var(--c-tx);border:1px solid var(--c-s3);border-radius:12px;padding:10px 14px;font-size:14px;box-shadow:0 10px 30px rgba(0,0,0,.35);animation:elxc-in .22s ease}
.elxc-toast.err{border-color:#7f1d1d;background:#2a1519}.elxc-toast.ok{border-color:#14532d}
.elxc-toast.out{opacity:0;transform:translateY(-6px);transition:.25s}
.elxc-tbtn{background:var(--c-ac);color:#fff;border:0;border-radius:8px;padding:5px 10px;font-size:13px;font-weight:600}
@keyframes elxc-in{from{opacity:0;transform:translateY(-8px)}}
.elxc-invite{position:fixed;top:14px;inset-inline:0;margin:0 auto;width:min(94vw,520px);z-index:100050;display:flex;align-items:center;gap:12px;background:var(--panel,#fff);color:var(--muted,#334155);border:1px solid var(--border-light,#e2e8f0);border-inline-start:4px solid var(--c-ok);border-radius:var(--radius-sm,12px);padding:12px 14px;box-shadow:var(--hover-shadow,0 20px 40px rgba(0,0,0,.25));animation:elxc-in .25s ease}
.elxc-inv-ic{width:42px;height:42px;border-radius:50%;background:rgba(34,197,94,.15);color:var(--c-ok);display:grid;place-items:center;flex:none}
.elxc-invite.ringing .elxc-inv-ic{animation:elxc-ring 1.2s infinite}
.elxc-inv-tx{flex:1;min-width:0;display:flex;flex-direction:column}.elxc-inv-tx span{font-size:13px;color:var(--muted-2,#64748b)}
@keyframes elxc-ring{0%,100%{transform:rotate(0)}15%{transform:rotate(-14deg)}30%{transform:rotate(12deg)}45%{transform:rotate(-8deg)}60%{transform:rotate(0)}}

/* buttons / inputs (modals follow the app theme variables) */
.elxc-btn{border:1px solid var(--border-light,#e2e8f0);background:var(--surface-alt,#f1f5f9);color:var(--muted,#334155);border-radius:var(--radius-sm,12px);padding:9px 16px;font-size:14px;font-weight:600;display:inline-flex;align-items:center;justify-content:center;gap:6px;text-decoration:none;transition:filter .15s}
.elxc-btn:hover{filter:brightness(.96)}.elxc-btn:disabled{opacity:.55;cursor:default}
.elxc-btn.primary{background:var(--accent,#2563eb);border-color:transparent;color:#fff}
.elxc-btn.danger{background:var(--c-red);border-color:transparent;color:#fff}
.elxc-btn.ghost{background:transparent}.elxc-btn.sm{padding:5px 10px;font-size:12px}.elxc-btn.block{width:100%;margin-top:8px}
.elxc-ibtn{background:transparent;border:0;color:inherit;width:34px;height:34px;border-radius:50%;display:inline-grid;place-items:center;flex:none}
.elxc-ibtn:hover{background:rgba(127,127,127,.18)}.elxc-ibtn.pri{background:var(--c-ac);color:#fff}
.elxc-in{width:100%;background:var(--input-bg,#fff);color:var(--muted,#334155);border:1px solid var(--border-light,#e2e8f0);border-radius:var(--radius-sm,10px);padding:9px 12px;font-size:14px;font-family:inherit}
.elxc-in.mono{font-family:ui-monospace,Menlo,Consolas,monospace;font-size:12px}
.elxc-in:focus{outline:2px solid var(--accent,#2563eb);outline-offset:1px}
.elxc-f{display:flex;flex-direction:column;gap:6px;margin-bottom:14px;font-size:13px;color:var(--muted-2,#64748b)}
.elxc-f>span{font-weight:600}
.elxc-sub{font-size:13px;color:var(--muted-2,#64748b);margin:0 0 12px}
.elxc-grid2{display:grid;grid-template-columns:1fr 1fr;gap:12px}
.elxc-opts{display:flex;flex-direction:column;border:1px solid var(--border-light,#e2e8f0);border-radius:var(--radius-sm,12px);overflow:hidden}
.elxc-row{display:flex;align-items:center;justify-content:space-between;gap:12px;padding:10px 12px;font-size:14px;color:var(--muted,#334155);cursor:pointer;position:relative;border-bottom:1px solid var(--border-light,#e2e8f0)}
.elxc-row:last-child{border-bottom:0}
.elxc-row input{position:absolute;opacity:0;pointer-events:none}
.elxc-sw{width:38px;height:22px;border-radius:20px;background:var(--switch-off,#cbd5e1);position:relative;flex:none;transition:.2s}
.elxc-sw::after{content:"";position:absolute;top:3px;inset-inline-start:3px;width:16px;height:16px;border-radius:50%;background:#fff;transition:.2s}
.elxc-row input:checked~.elxc-sw{background:var(--accent,#2563eb)}
.elxc-row input:checked~.elxc-sw::after{inset-inline-start:19px}
.elxc-row input:focus-visible~.elxc-sw{outline:2px solid var(--accent,#2563eb);outline-offset:2px}
.elxc-menu .elxc-opts{border-color:var(--c-s3)}.elxc-menu .elxc-row{color:var(--c-tx);border-color:var(--c-s3)}
.elxc-seg{display:flex;gap:8px;flex-wrap:wrap}
.elxc-seg label{display:flex;align-items:center;gap:6px;padding:8px 12px;border:1px solid var(--border-light,#e2e8f0);border-radius:var(--radius-sm,12px);cursor:pointer;color:var(--muted,#334155);font-size:14px}
.elxc-seg i{font-style:normal}
.elxc-members{max-height:170px;overflow:auto;margin-top:8px;border:1px solid var(--border-light,#e2e8f0);border-radius:var(--radius-sm,12px);padding:4px}
.elxc-hub{max-height:300px;overflow:auto;border:1px solid var(--border-light,#e2e8f0);border-radius:var(--radius-sm,12px)}
.elxc-hubrow{display:flex;align-items:center;gap:8px;padding:10px 12px;border-bottom:1px solid var(--border-light,#e2e8f0)}
.elxc-hubrow:last-child{border-bottom:0}
.elxc-hubrow .tx{flex:1;min-width:0}
.elxc-hubrow .tx b{display:block;overflow:hidden;text-overflow:ellipsis;white-space:nowrap}
.elxc-hubrow .tx small{opacity:.7}
.elxc-mem{display:flex;align-items:center;gap:10px;padding:6px 8px;border-radius:8px;cursor:pointer;color:var(--muted,#334155);font-size:14px}
.elxc-mem:hover{background:var(--surface-alt,#f1f5f9)}

/* avatar */
.elxc-av{--h:210;display:grid;place-items:center;border-radius:50%;background:hsl(var(--h) 45% 38%);color:#fff;font-weight:700;font-style:normal;letter-spacing:.02em}
.elxc-av.sm{width:30px;height:30px;font-size:12px;flex:none}
.elxc-av.big{width:96px;height:96px;font-size:34px}

/* modal */
.elxc-ov{position:fixed;inset:0;z-index:100000;background:var(--overlay,rgba(0,0,0,.55));display:grid;place-items:center;padding:14px;animation:elxc-fade .15s}
@keyframes elxc-fade{from{opacity:0}}
.elxc-modal{background:var(--panel,#fff);color:var(--muted,#334155);width:min(100%,460px);max-height:94vh;display:flex;flex-direction:column;border-radius:var(--radius,16px);box-shadow:var(--hover-shadow,0 25px 60px rgba(0,0,0,.4));border:1px solid var(--border-light,#e2e8f0)}
.elxc-modal.wide{width:min(100%,780px)}
.elxc-mh{display:flex;align-items:center;justify-content:space-between;padding:14px 18px;border-bottom:1px solid var(--border-light,#e2e8f0);font-size:16px}
.elxc-mb{padding:18px;overflow:auto}
.elxc-mf{display:flex;gap:10px;justify-content:flex-end;flex-wrap:wrap;padding:12px 18px;border-top:1px solid var(--border-light,#e2e8f0)}
.elxc-info{margin:0;line-height:1.7}
.elxc-waiting{display:flex;flex-direction:column;align-items:center;gap:14px;padding:18px 0}
.elxc-spin{width:38px;height:38px;border-radius:50%;border:3px solid var(--border-light,#e2e8f0);border-top-color:var(--accent,#2563eb);animation:elxc-spin 1s linear infinite}
@keyframes elxc-spin{to{transform:rotate(360deg)}}

/* pre-join */
.elxc-pre{display:grid;grid-template-columns:1.15fr 1fr;gap:20px}
.elxc-prev{position:relative;aspect-ratio:4/3;background:#0b1220;border-radius:var(--radius-sm,14px);overflow:hidden;display:grid;place-items:center}
.elxc-prev video{position:absolute;inset:0;width:100%;height:100%;object-fit:cover}
.elxc-prev video.mirror{transform:scaleX(-1)}
.elxc-prev-ctl{position:absolute;bottom:12px;inset-inline:0;display:flex;gap:12px;justify-content:center}
.elxc-rbtn{width:46px;height:46px;border-radius:50%;border:1px solid rgba(255,255,255,.25);background:rgba(15,23,42,.65);color:#fff;display:grid;place-items:center;backdrop-filter:blur(6px)}
.elxc-rbtn.off{background:var(--c-red);border-color:transparent}.elxc-rbtn:disabled{opacity:.4}
.elxc-meter{position:absolute;top:10px;inset-inline:10px;height:4px;border-radius:4px;background:rgba(255,255,255,.18);overflow:hidden}
.elxc-meter i{display:block;height:100%;width:0;background:var(--c-ok);transition:width .08s linear}
.elxc-pre-r h4{margin:0 0 4px;font-size:18px;color:var(--muted,#334155);word-break:break-word}
.elxc-warn{display:flex;flex-direction:column;gap:8px;align-items:flex-start;border:1px solid #f59e0b;background:rgba(245,158,11,.1);border-radius:var(--radius-sm,12px);padding:12px;margin-bottom:14px;font-size:13px;color:var(--muted,#334155)}
@media(max-width:680px){.elxc-pre{grid-template-columns:1fr}.elxc-grid2{grid-template-columns:1fr}}

/* ============ call window ============ */
.elxc-win{position:fixed;z-index:99990;background:var(--c-bg);color:var(--c-tx);display:flex;flex-direction:column;overflow:hidden}
.elxc-win.full{inset:0}
.elxc-top{display:flex;align-items:center;justify-content:space-between;gap:10px;padding:10px 14px;background:var(--c-s1);border-bottom:1px solid var(--c-s3);flex:none}
.elxc-ttl{display:flex;align-items:center;gap:10px;min-width:0}
.elxc-ttl .ttl{font-size:15px;white-space:nowrap;overflow:hidden;text-overflow:ellipsis;max-width:34vw}
.elxc-ttl .timer{font-variant-numeric:tabular-nums;color:var(--c-mu);font-size:13px}
.chip{display:inline-flex;align-items:center;gap:4px;padding:3px 8px;border-radius:20px;background:var(--c-s2);font-size:12px;color:var(--c-mu)}
.chip.bad{color:var(--c-warn)}
.bars{display:inline-flex;align-items:flex-end;gap:2px;height:13px}
.bars s{width:3px;background:var(--c-s3);border-radius:1px;text-decoration:none;display:block}
.bars s:nth-child(1){height:4px}.bars s:nth-child(2){height:7px}.bars s:nth-child(3){height:10px}.bars s:nth-child(4){height:13px}
.bars.b1 s:nth-child(-n+1),.bars.b2 s:nth-child(-n+2),.bars.b3 s:nth-child(-n+3),.bars.b4 s{background:var(--c-ok)}
.bars.b1 s:nth-child(1),.bars.b2 s:nth-child(-n+2){background:var(--c-warn)}
.elxc-top-r{display:flex;gap:2px;flex:none}
.elxc-body{flex:1;min-height:0;display:flex;position:relative}
.elxc-stage{flex:1;min-width:0;position:relative;padding:10px;display:flex}
.elxc-grid{flex:1;display:grid;grid-template-columns:repeat(var(--cols,1),minmax(0,1fr));grid-auto-rows:minmax(0,1fr);gap:10px;position:relative}
.elxc-stage.speaker{gap:10px}
.elxc-mainwrap{flex:1;min-width:0;display:flex}
.elxc-mainwrap .elxc-tile{flex:1}
.elxc-strip{width:190px;display:flex;flex-direction:column;gap:10px;overflow:auto;flex:none}
.elxc-strip .elxc-tile{aspect-ratio:16/10;flex:none}

/* tile */
.elxc-tile{position:relative;background:var(--c-s2);border-radius:14px;overflow:hidden;min-width:0;min-height:0;display:grid;place-items:center;--lvl:0;transition:box-shadow .12s}
.elxc-tile video{position:absolute;inset:0;width:100%;height:100%;object-fit:cover;background:#000}
.elxc-tile.screen video{object-fit:contain}
.elxc-tile.mirror video{transform:scaleX(-1)}
.elxc-tile.speaking{box-shadow:0 0 0 calc(2px + var(--lvl)*5px) color-mix(in srgb,var(--c-ac) 80%,#fff)}
.elxc-tile .elxc-av{width:clamp(48px,26%,110px);aspect-ratio:1;font-size:clamp(18px,3.2vw,38px)}
.elxc-tname{position:absolute;bottom:8px;inset-inline-start:8px;max-width:calc(100% - 16px);padding:3px 9px;border-radius:8px;background:rgba(8,13,24,.62);font-size:12px;white-space:nowrap;overflow:hidden;text-overflow:ellipsis;backdrop-filter:blur(4px)}
.elxc-tbadges{position:absolute;top:8px;inset-inline-start:8px;display:flex;gap:5px}
.bd{display:inline-grid;place-items:center;min-width:22px;height:22px;border-radius:11px;padding:0 5px;background:rgba(8,13,24,.62);font-style:normal;font-size:13px}
.bd.red{background:var(--c-red)}.bd.amber{background:var(--c-warn);color:#111}
.elxc-tact{position:absolute;top:6px;inset-inline-end:6px;display:flex;gap:4px;opacity:0;transition:.15s}
.elxc-tile:hover .elxc-tact,.elxc-tile:focus-within .elxc-tact{opacity:1}
@media(hover:none){.elxc-tact{opacity:1}}
.elxc-tb{width:28px;height:28px;border-radius:50%;border:0;background:rgba(8,13,24,.7);color:#fff;display:grid;place-items:center}
.elxc-tile.pip{position:absolute;z-index:3;width:min(26%,220px);aspect-ratio:4/3;inset-inline-end:16px;bottom:16px;box-shadow:0 6px 20px rgba(0,0,0,.5);border:2px solid var(--c-s3)}
.elxc-grid.pipmode{display:flex}.elxc-grid.pipmode>.elxc-tile:not(.pip){flex:1}
.elxc-flies{position:absolute;inset:0;pointer-events:none;overflow:hidden;z-index:6}
.elxc-fly{position:absolute;bottom:10%;display:flex;flex-direction:column;align-items:center;animation:elxc-fly 2.5s ease-out forwards}
.elxc-fly b{font-size:38px}.elxc-fly span{font-size:11px;background:rgba(8,13,24,.7);border-radius:8px;padding:1px 7px}
@keyframes elxc-fly{to{transform:translateY(-62vh);opacity:0}}

/* side panel */
.elxc-side{width:340px;flex:none;background:var(--c-s1);border-inline-start:1px solid var(--c-s3);display:flex;flex-direction:column;min-height:0}
.elxc-tabs{display:flex;align-items:center;gap:2px;padding:8px;border-bottom:1px solid var(--c-s3)}
.elxc-tabs>button:not(.x){background:transparent;border:0;color:var(--c-mu);padding:7px 11px;border-radius:9px;font-size:13px;font-weight:600;display:flex;gap:6px;align-items:center}
.elxc-tabs>button.on{background:var(--c-s2);color:var(--c-tx)}
.elxc-tabs .x{margin-inline-start:auto}
.cnt{font-style:normal;background:var(--c-s3);border-radius:10px;padding:0 6px;font-size:11px}.cnt.unread{background:var(--c-red);color:#fff}
.elxc-pane{flex:1;min-height:0;overflow:auto;padding:10px;display:flex;flex-direction:column}
.elxc-pane[data-pane=chat]{padding:0}
.elxc-pane .elxc-f,.elxc-pane .elxc-row{color:var(--c-tx)}
.elxc-pane .elxc-in{background:var(--c-bg);color:var(--c-tx);border-color:var(--c-s3)}
.elxc-pane .elxc-opts{border-color:var(--c-s3)}.elxc-pane .elxc-row{border-color:var(--c-s3)}
.elxc-ph{display:flex;align-items:center;justify-content:space-between;color:var(--c-mu);font-size:12px;font-weight:700;padding:8px 4px}
.elxc-pi{display:flex;align-items:center;gap:10px;padding:7px 6px;border-radius:10px}.elxc-pi:hover{background:var(--c-s2)}
.elxc-pi .nm{flex:1;min-width:0;font-size:14px;white-space:nowrap;overflow:hidden;text-overflow:ellipsis}
.elxc-pi .tag{font-style:normal;font-size:10px;background:var(--c-ac);color:#fff;border-radius:6px;padding:1px 6px;margin-inline-start:6px}
.elxc-pi .st{display:flex;gap:6px;align-items:center;color:var(--c-mu)}.elxc-pi .st .em{font-style:normal}
.elxc-msgs{flex:1;overflow:auto;padding:12px;display:flex;flex-direction:column;gap:10px}
.elxc-msg{max-width:88%;background:var(--c-s2);border-radius:12px;padding:7px 11px;align-self:flex-start;word-break:break-word}
.elxc-msg.me{align-self:flex-end;background:color-mix(in srgb,var(--c-ac) 45%,var(--c-s2))}
.elxc-msg .mh{display:flex;gap:8px;align-items:baseline;font-size:12px}.elxc-msg time{color:var(--c-mu);font-size:10px}
.elxc-msg .mt{font-size:14px;white-space:pre-wrap}
.elxc-send{display:flex;gap:8px;padding:10px;border-top:1px solid var(--c-s3)}

/* control bar */
.elxc-bar{flex:none;background:var(--c-s1);border-top:1px solid var(--c-s3);padding:10px;padding-bottom:max(10px,env(safe-area-inset-bottom))}
.elxc-bar-c{display:flex;gap:8px;justify-content:center;align-items:center;flex-wrap:wrap}
.elxc-split{display:inline-flex;align-items:center;background:var(--c-s2);border-radius:26px}
.elxc-split .elxc-cb{background:transparent}.elxc-split .elxc-cb.off{background:#7f1d1d}
.elxc-caret{background:transparent;border:0;color:var(--c-mu);width:24px;height:48px;display:grid;place-items:center}
.elxc-cb{position:relative;width:48px;height:48px;border-radius:50%;border:0;background:var(--c-s2);color:var(--c-tx);display:inline-grid;place-items:center;transition:background .15s,transform .1s}
.elxc-cb:hover{background:var(--c-s3)}.elxc-cb:active{transform:scale(.94)}
.elxc-cb:disabled{opacity:.4;cursor:default}
.elxc-cb.off{background:#7f1d1d;color:#fecaca}
.elxc-cb.on{background:var(--c-ac);color:#fff}
.elxc-cb .em{font-size:20px}
.elxc-cb.leave{width:64px;border-radius:26px;background:var(--c-red);color:#fff}.elxc-cb.leave svg{transform:rotate(135deg)}
.elxc-cb .bdg{position:absolute;top:-3px;inset-inline-end:-3px;min-width:18px;height:18px;border-radius:9px;background:var(--c-red);color:#fff;font-size:11px;font-style:normal;display:grid;place-items:center;padding:0 4px}
.elxc-cb:focus-visible,.elxc-ibtn:focus-visible,.elxc-tb:focus-visible{outline:2px solid #fff;outline-offset:2px}

/* popup menu */
.elxc-menu{position:fixed;z-index:100200;min-width:200px;max-width:92vw;background:#18243b;color:var(--c-tx);border:1px solid var(--c-s3);border-radius:14px;padding:6px;box-shadow:0 18px 44px rgba(0,0,0,.5);animation:elxc-in .14s ease}
.elxc-menu.wide{width:300px;padding:14px}.elxc-menu.row{display:flex;gap:2px;min-width:0;padding:6px}
.elxc-menu .elxc-f{color:var(--c-mu)}.elxc-menu .elxc-in{background:var(--c-bg);color:var(--c-tx);border-color:var(--c-s3)}
.elxc-mi{display:flex;align-items:center;gap:10px;width:100%;background:transparent;border:0;color:inherit;padding:9px 11px;border-radius:9px;font-size:14px;text-align:start}
.elxc-mi:hover{background:var(--c-s2)}.elxc-mi.danger{color:#fca5a5}.elxc-mi .sp{width:16px;display:inline-block}.elxc-mi span{flex:1}
.elxc-msep{height:1px;background:var(--c-s3);margin:5px 4px}
.elxc-em{background:transparent;border:0;font-size:24px;width:42px;height:42px;border-radius:10px}.elxc-em:hover{background:var(--c-s2)}

/* ============ mini mode: the page stays fully usable behind it ============ */
.elxc-mini-ctl{display:none}
.elxc-hint{display:none}
.elxc-win.mini{inset:auto;right:16px;bottom:16px;width:min(300px,72vw);border-radius:16px;border:1px solid var(--c-s3);box-shadow:0 16px 44px rgba(0,0,0,.5);cursor:grab;touch-action:none;user-select:none}
.elxc-win.mini.drag{cursor:grabbing}
.elxc-win.mini .elxc-top,.elxc-win.mini .elxc-bar,.elxc-win.mini .elxc-side,.elxc-win.mini .elxc-strip,.elxc-win.mini .elxc-tact{display:none!important}
.elxc-win.mini .elxc-body{display:block}
.elxc-win.mini .elxc-stage{padding:0;aspect-ratio:16/10;display:flex}
.elxc-win.mini .elxc-tile{border-radius:0}
.elxc-win.mini .elxc-mini-ctl{display:flex;gap:8px;justify-content:center;padding:8px;background:var(--c-s1)}
.elxc-win.mini .elxc-mini-ctl .elxc-cb{width:40px;height:40px}.elxc-win.mini .elxc-mini-ctl .elxc-cb.leave{width:52px}
.elxc-win.mini .elxc-hint{display:block;position:absolute;top:6px;inset-inline:6px;font-size:11px;text-align:center;background:rgba(8,13,24,.8);border-radius:8px;padding:3px 6px;opacity:0;transition:.3s;pointer-events:none}
.elxc-win.mini .elxc-hint.show{opacity:1}

/* ============ small screens ============ */
@media(max-width:760px){
  .elxc-cb.hide-sm{display:none}
  .elxc-cb{width:44px;height:44px}.elxc-caret{height:44px;width:20px}
  .elxc-bar-c{gap:6px}
  .elxc-side{position:absolute;inset:0;width:auto;z-index:8;border:0}
  .elxc-strip{position:absolute;bottom:8px;inset-inline:8px;width:auto;flex-direction:row;z-index:2;overflow-x:auto}
  .elxc-strip .elxc-tile{width:112px;aspect-ratio:3/4}
  .elxc-stage.speaker{flex-direction:column}
  .elxc-ttl .ttl{max-width:40vw}
  .elxc-tile.pip{width:30%}
}
@media(prefers-reduced-motion:reduce){.elxc *{animation:none!important;transition:none!important}}
body.elxc-incall:not(.elxc-mini-on){overflow:hidden}
"""

SW_JS = r"""/* eleXify Byte Box - call notifications.
   No fetch handling, no caching and no push service: the page long-polls the device itself and asks this
   worker to display the notification, so everything works on an offline hotspot. */
self.addEventListener('install', function () { self.skipWaiting(); });
self.addEventListener('activate', function (e) { e.waitUntil(self.clients.claim()); });
self.addEventListener('notificationclick', function (e) {
  e.notification.close();
  const d = e.notification.data || {};
  if (e.action === 'decline') {      /* "Decline" pressed on the notification: tell the pages, do not open anything */
    e.waitUntil(self.clients.matchAll({ type: 'window', includeUncontrolled: true }).then(function (list) {
      list.forEach(function (c) { try { c.postMessage({ type: 'elxc-decline', tag: e.notification.tag }); } catch (err) { /* ignore */ } });
    }));
    return;
  }
  e.waitUntil((async function () {
    const list = await self.clients.matchAll({ type: 'window', includeUncontrolled: true });
    for (const c of list) {
      try { await c.focus(); c.postMessage({ type: 'elxc-open', tag: e.notification.tag }); return; } catch (err) { /* try the next window */ }
    }
    if (self.clients.openWindow) await self.clients.openWindow(d.url || '/?call=1');
  })());
});
"""

ASSET_VER = hashlib.sha1((WIDGET_JS + WIDGET_CSS).encode("utf-8")).hexdigest()[:10]