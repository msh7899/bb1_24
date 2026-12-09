#!/usr/bin/env python3
# ===== OTA-GUARD-BEGIN ======================================================
# Update safety net. It MUST stay at the very top of app.py: it runs before any
# other project module (extra, assistant, pwa, videocall) is imported, so a broken
# file that arrived through an update cannot stop it. If a new version never stays
# healthy, the backed-up files are restored automatically and the app restarts
# itself with the old code. (Details: "OTA UPDATE" section further down.)
import os as _os, sys as _sys, json as _json, shutil as _shutil, tempfile as _tempfile, time as _time

_OTA_DIR = _os.path.join(_os.path.expanduser("~/.eleXify"), "update")
_OTA_STATE = _os.path.join(_OTA_DIR, "state.json")
_OTA_MAX_BOOTS = 3          # starts allowed for an unconfirmed update before rollback


def _ota_state_load():
    try:
        with open(_OTA_STATE, "r", encoding="utf-8") as f:
            d = _json.load(f)
        return d if isinstance(d, dict) else {}
    except Exception:
        return {}


def _ota_state_save(st):
    _os.makedirs(_OTA_DIR, exist_ok=True)
    fd, tmp = _tempfile.mkstemp(prefix=".state_", dir=_OTA_DIR)
    try:
        with _os.fdopen(fd, "w", encoding="utf-8") as f:
            _json.dump(st, f, indent=2)
            f.flush()
            _os.fsync(f.fileno())
        _os.replace(tmp, _OTA_STATE)
    except Exception:
        try:
            _os.unlink(tmp)
        except OSError:
            pass
        raise


def _ota_restore_files(p):
    """Put every backed-up file of a pending update back in place."""
    code_dir, backup_dir = p.get("code_dir"), p.get("backup_dir")
    for module, info in (p.get("files") or {}).items():
        local = _os.path.join(code_dir, f"{module}.py")
        bak = _os.path.join(backup_dir, f"{module}.py")
        try:
            if info.get("had") and _os.path.exists(bak):
                fd, tmp = _tempfile.mkstemp(prefix=f".{module}_rb_", dir=code_dir)
                _os.close(fd)
                _shutil.copy2(bak, tmp)
                _os.replace(tmp, local)
            elif not info.get("had") and _os.path.exists(local):
                _os.remove(local)
        except Exception as e:
            print(f"[UPDATE] restore of {module}.py failed:", e)


def _ota_rollback(restart=True, reason=""):
    """Undo the pending update (if any), remember the bad files, restart the app.
    Returns True if there was something to roll back."""
    st = _ota_state_load()
    p = st.get("pending")
    if not isinstance(p, dict):
        return False
    print("[UPDATE] rolling back the last update:", reason)
    _ota_restore_files(p)
    bad = set(st.get("bad_hashes", []))
    bad.update(i.get("new_sha") for i in (p.get("files") or {}).values() if i.get("new_sha"))
    st["bad_hashes"] = sorted(bad)
    st["last_rollback"] = {"files": sorted((p.get("files") or {}).keys()),
                           "reason": str(reason)[:200], "time": int(_time.time())}
    st.pop("pending", None)
    _ota_state_save(st)
    if restart:
        try:
            _sys.stdout.flush()
            _os.execv(_sys.executable, [_sys.executable] + _sys.argv)
        except Exception as e:
            print("[UPDATE] automatic restart failed, please power-cycle the device:", e)
    return True


def _ota_rollback_if_pending(reason):
    """Called when a module fails to load: if that happened right after an update,
    undo the update at once. Does nothing (returns False) otherwise."""
    try:
        return _ota_rollback(True, reason)
    except Exception as e:
        print("[UPDATE] rollback error:", e)
        return False


def _ota_boot_guard(restart=True):
    """Each start while an update is still unconfirmed counts as one attempt."""
    st = _ota_state_load()
    p = st.get("pending")
    if not isinstance(p, dict):
        return
    p["attempts"] = int(p.get("attempts", 0)) + 1
    if p["attempts"] >= _OTA_MAX_BOOTS:
        _ota_rollback(restart, "the update never became healthy")
        return
    st["pending"] = p
    _ota_state_save(st)
    print(f"[UPDATE] update waiting for confirmation, start {p['attempts']}/{_OTA_MAX_BOOTS}")


try:
    _ota_boot_guard()
except Exception as _ota_err:
    print("[UPDATE] boot guard error:", _ota_err)
# ===== OTA-GUARD-END ========================================================

try:
    import extra
except Exception as _extra_err:
    _ota_rollback_if_pending("extra: %r" % (_extra_err,))
    raise
import os
import stat
import urllib.request
import tempfile
import sys
import threading
import time
import threading
import shutil
import json
import subprocess
import zipfile
import io
import shlex
import hashlib
import secrets
from datetime import timedelta
from functools import wraps
from gpiozero import LED, Button
from flask import Flask, render_template_string, request, send_from_directory, redirect, jsonify, session, Response, g, abort
from werkzeug.security import generate_password_hash, check_password_hash

# -----------------------------
# so farsogood MAX_CONCURRENT_UPLOAD_WRITES = 2   CHUNK_SIZE= 16
# -----------------------------
HOTSPOT_CONNECTION_NAME = "eleXifyHotspot"  
WIFI_INTERFACE = "wlan0"  

led = LED(14)
shutdown_btn = Button(17, pull_up=True, bounce_time=0.1, hold_time=1)
def bring_down_hotspot():
    """Try to bring down the hotspot connection (best-effort)."""
    try:
        rc, out = run_cmd_out(f"sudo nmcli connection down {shlex.quote(HOTSPOT_CONNECTION_NAME)}")
        # try delete? skip by default to keep connection object
        return rc == 0, out
    except Exception as e:
        return False, str(e)

def connect_to_wifi(ssid, psk, timeout=30):
    """
    Try to connect to a given Wi-Fi SSID using nmcli.
    Returns (ok, output).
    Requires nmcli/NetworkManager.
    """
    if not shutil.which("nmcli"):
        return False, "nmcli not installed"
    try:
        # SECURITY: always shell-escape user-controlled values (ssid/psk) before
        # interpolating them into a shell=True command string, otherwise a
        # crafted SSID/password (e.g. containing a single quote) could break
        # out of the quoting and execute arbitrary root commands.
        ssid_q = shlex.quote(str(ssid))
        # try quick direct connect (works if NetworkManager can manage it)
        cmd = f"sudo nmcli device wifi connect {ssid_q}"
        if psk:
            cmd += f" password {shlex.quote(str(psk))}"
        cmd += f" ifname {shlex.quote(WIFI_INTERFACE)}"
        rc, out = run_cmd_out(cmd, timeout=timeout)
        if rc == 0:
            return True, out
        # fallback: create a connection then bring up (safer)
        conn_name = f"elexify-sta-{int(time.time())}"
        conn_name_q = shlex.quote(conn_name)
        rc_add, out_add = run_cmd_out(
            f"sudo nmcli connection add type wifi ifname {shlex.quote(WIFI_INTERFACE)} con-name {conn_name_q} ssid {ssid_q}"
        )
        if rc_add != 0:
            return False, f"connect add failed: {out_add}"
        # configure security
        if psk:
            rc_mod, out_mod = run_cmd_out(
                f"sudo nmcli connection modify {conn_name_q} wifi-sec.key-mgmt wpa-psk wifi-sec.psk {shlex.quote(str(psk))}"
            )
        rc_up, out_up = run_cmd_out(f"sudo nmcli connection up {conn_name_q}", timeout=timeout)
        return rc_up == 0, out_up
    except Exception as e:
        return False, str(e)
    
def _shutdown_now():   
    os.system("sudo shutdown -h now")
shutdown_btn.when_held = _shutdown_now

press_count = 0
press_lock = threading.Lock()
press_window = 5.0   # seconds: بازه زمانی برای شمردن 5 فشار متوالی (قابل تغییر)
press_timer = None

def _reset_press_counter():
    global press_count, press_timer
    with press_lock:
        press_count = 0
        press_timer = None
        print("[BTN] press counter reset")

def _on_button_pressed():
    """هر بار که دکمه فشار داده شد این تابع اجرا می‌شود (کوتاه فشار)."""
    global press_count, press_timer
    with press_lock:
        press_count += 1
        print(f"[BTN] pressed (count={press_count})")
        # اگر اولین فشار است، تایمر بازنشانی را اجرا کن/ریست کن
        if press_timer:
            try:
                press_timer.cancel()
            except Exception:
                pass
        # شروع تایمر جدید برای بازنشانی شمارش پس از press_window ثانیه
        press_timer = threading.Timer(press_window, _reset_press_counter)
        press_timer.daemon = True
        press_timer.start()

        # وقتی به 5 فشار رسیدیم -> ریست تنظیمات به دیفالت
        # وقتی به 5 فشار رسیدیم -> فقط SSID و رمز هات‌اسپات را به دیفالت برگردان
        if press_count >= 5:
            print("[BTN] 5 consecutive presses detected -> resetting ONLY hotspot SSID/PSK to DEFAULT")
            try:
                # تنظیمات فعلی را بارگذاری کن (شامل کلاینت‌ها، رمز ادمین، پروژه‌ها ...)
                current = load_settings()
                # فقط دو کلید مربوط به هات‌اسپات را به مقدار پیش‌فرض ست کن
                current["hotspot_ssid"] = DEFAULT_SETTINGS["hotspot_ssid"]
                current["hotspot_psk"]  = DEFAULT_SETTINGS["hotspot_psk"]
                current["admin_user"] = DEFAULT_SETTINGS["admin_user"]
                current["admin_pass_hash"]  = DEFAULT_SETTINGS["admin_pass_hash"]
                current["admin_auth_version"]  = DEFAULT_SETTINGS["admin_auth_version"]
                
                
                save_settings(current)
                print("[SETTINGS] Hotspot SSID/PSK reset to default (clients, admin, projects, and all other settings preserved).")
                # اعمال تنظیمات هات‌اسپات جدید
                try:
                    ok, out = apply_hotspot_settings(current["hotspot_ssid"], current["hotspot_psk"])
                    print(f"[HOTSPOT] apply after reset -> ok={ok}, info={out}")
                except Exception as e:
                    print("[HOTSPOT] apply after reset failed:", e)
                # نشانگر بصری با LED (سه بار چشمک سریع)
                try:
                    for _ in range(3):
                        led.off(); time.sleep(0.12)
                        led.on(); time.sleep(0.12)
                except Exception:
                    pass
            except Exception as e:
                print("[ERROR] Failed to reset hotspot settings:", e)
            # در نهایت شمارنده را ریست کن
            _reset_press_counter()


shutdown_btn.when_pressed = _on_button_pressed


WEB_PORT = 5000
USB_MOUNT = "/media/usb"  # مسیر ثابت برای مونت همه فلش‌ها

# -----------------------------
# Chunked Upload configuration
# -----------------------------
# Every HTTP request made by the uploader (chunk or otherwise) must stay at or
# under this size so large files can still be uploaded through Cloudflare
# Tunnel's 100MB per-request limit (and any other reverse proxy with a
# similar cap). Files <= CHUNK_SIZE go up in a single request; larger files
# are split client-side into sequential chunks of up to CHUNK_SIZE bytes.
# 32 MiB keeps the request comfortably below Cloudflare's per-request limit
# while reducing HTTP/request overhead compared with smaller chunks. The server
# streams each request in 1 MiB blocks, so chunk size does not mean 32 MiB RAM usage.
CHUNK_SIZE = 16 * 1024 * 1024  # 32 MiB per HTTP request; larger chunks reduce HTTP/Cloudflare overhead
UPLOAD_FILE_SUFFIX = ".upload"
SETTINGS_DIR = os.path.expanduser("~/.eleXify")
os.makedirs(SETTINGS_DIR, exist_ok=True)
SETTINGS_FILE = os.path.join(SETTINGS_DIR, "settings.json")
settings_lock = threading.Lock()

usb_changed = False
previous_mount = None

# -----------------------------
# SECURITY: default Web UI login credentials
# -----------------------------
# Single source of truth for the factory-default admin login. The hash is
# computed exactly once (here) using the same Werkzeug hashing mechanism
# used everywhere else in the app, so it is never duplicated or re-derived
# elsewhere. After a Factory Reset (5 button presses) this is exactly what
# gets written back into settings.json, so elexify/elexify always works
# again with no manual file edits required.
DEFAULT_ADMIN_USERNAME = "admin"
DEFAULT_ADMIN_PASSWORD = "admin"
DEFAULT_ADMIN_PASSWORD_HASH = generate_password_hash(DEFAULT_ADMIN_PASSWORD)
# Bumping this value (done automatically whenever the admin credentials are
# changed, and reset back to this fixed default on Factory Reset) instantly
# invalidates every existing browser session across the whole app.
DEFAULT_ADMIN_AUTH_VERSION = secrets.token_hex(8)

# تنظیمات پیش‌فرض
DEFAULT_SETTINGS = {
    "allow_delete": True,
    "allow_rename": True,
    "allow_upload": True,
    "allow_download": True,
    "allow_mkdir": True,  # گزینه جدید برای ساخت پوشه
    "allow_multiselect": True,  # گزینه جدید برای انتخاب چندگانه
    "allow_search": True,  # گزینه جدید برای فعال/غیرفعال کردن سرچ فایل
    # ---- Guest (no-login) shared folder: OFF by default ----
    "guest_enabled": False,
    "guest_folder": "",            # path relative to the USB root, e.g. "Public/Drop"
    "guest_allow_upload": False,
    "guest_allow_download": False,
    "allow_show_files_when_download_disabled": True,  # جدید: نمایش فایل‌ها وقتی دانلود غیرفعال است
    "allow_client_calls": True,  # master switch: may clients start video/audio calls? (per-client override: permissions.allow_call)
    # SECURITY: the Web UI login password is NEVER stored as plain text.
    # Only its Werkzeug hash is persisted. See DEFAULT_ADMIN_* above.
    "admin_user": DEFAULT_ADMIN_USERNAME,
    "admin_pass_hash": DEFAULT_ADMIN_PASSWORD_HASH,
    "admin_auth_version": DEFAULT_ADMIN_AUTH_VERSION, 
    "hotspot_ssid": "eleXify",
    "hotspot_psk": "12345678",
    # New network mode settings
    "network_mode": "hotspot",          # "hotspot" or "wifi"
    "wifi_ssid": "",
    "wifi_psk": ""
}

# -----------------------------
# HTML (به‌روز شده با پنل تنظیمات و طراحی حرفه‌ای و قابلیت انتخاب چندگانه)
# -----------------------------
HTML_PAGE = r"""
<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1">
<title data-i18n="file_manager">File Manager</title>
<script>
  // Set once server-side: true only for an authenticated Admin/Device
  // session (as opposed to a restricted Client session).
  window.SERVER_IS_ADMIN = {{ 'true' if server_is_admin else 'false' }};
  // Set once server-side: true only for a restricted Client session, with
  // that client's username so it can be shown at the top of the page.
  window.SERVER_IS_CLIENT = {{ 'true' if client_username else 'false' }};
  window.CLIENT_USERNAME = {{ client_username|tojson if client_username else 'null' }};
  window.CSRF_TOKEN = {{ csrf_token|tojson }};
  window.csrfPost = function(url, data) {
    return fetch(url, {
      method: 'POST',
      headers: {
        'X-CSRF-Token': window.CSRF_TOKEN,
        'Content-Type': 'application/x-www-form-urlencoded;charset=UTF-8'
      },
      body: new URLSearchParams(data)
    });
  };
  window.mountPath = function(dir, name) {
    const base = (dir || '/').replace(/^\/+|\/+$/g, '');
    return base ? base + '/' + name : name;
  };
</script>
<script>
  // Applied before the stylesheet paints so the page never flashes light
  // mode for a frame before switching to the user's saved preference.
  (function(){
    try{
      var t = localStorage.getItem('ui-theme');
      if (t === 'dark') document.documentElement.setAttribute('data-theme', 'dark');
    } catch(e){}
  })();
</script>
<style>
  :root{
    --bg: #f8fafc;
    --panel: #ffffff;
    --surface-alt: #f1f5f9;
    --surface-alt-2: #e2e8f0;
    --input-bg: #ffffff;
    --switch-off: #cbd5e1;
    --overlay: rgba(0, 0, 0, 0.5);
    --accent: #2563eb;
    --accent-2: #1e40af;
    --accent-light: #3b82f6;
    --muted: #334155;
    --muted-2: #64748b;
    --border-light: #e2e8f0;
    --card-shadow: 0 20px 25px -5px rgba(0, 0, 0, 0.05), 0 10px 10px -5px rgba(0, 0, 0, 0.01);
    --hover-shadow: 0 25px 30px -12px rgba(0, 0, 0, 0.15);
    --radius: 16px;
    --radius-sm: 12px;
    --transition: all 0.2s ease;
  }
  /* Dark mode: overriding the variables above is enough to re-theme every
     panel, card, modal, input, and settings section built on top of them,
     since virtually nothing in this page uses a hardcoded light color. */
  html[data-theme="dark"]{
    --bg: #0f172a;
    --panel: #1e293b;
    --surface-alt: #253449;
    --surface-alt-2: #334155;
    --input-bg: #0f172a;
    --switch-off: #475569;
    --overlay: rgba(0, 0, 0, 0.65);
    --accent: #3b82f6;
    --accent-2: #60a5fa;
    --accent-light: #60a5fa;
    --muted: #e2e8f0;
    --muted-2: #94a3b8;
    --border-light: #334155;
    --card-shadow: 0 20px 25px -5px rgba(0, 0, 0, 0.35), 0 10px 10px -5px rgba(0, 0, 0, 0.2);
    --hover-shadow: 0 25px 30px -12px rgba(0, 0, 0, 0.55);
  }
  html[data-theme="dark"] body{
    background: var(--bg);
  }
  * {
    box-sizing: border-box;
  }
  html,body{
    height:100%;
    margin:0;
    font-family: 'Inter', system-ui, -apple-system, BlinkMacSystemFont, 'Segoe UI', Roboto, sans-serif;
    background: var(--bg);
    color: var(--muted);
    -webkit-font-smoothing: antialiased;
    line-height: 1.5;
  }
  .wrap{
    max-width: 1280px;
    margin: 0 auto;
    padding: 24px;
  }
  header{
    display: flex;
    justify-content: space-between;
    align-items: center;
    margin-bottom: 28px;
    flex-wrap: wrap;
    gap: 16px;
  }
    .logo-area {
    display: flex;
    align-items: center;
    gap: 12px;
    position: relative;
    }

    .logo {
    width: 104px;
    height: 60px;
    background: linear-gradient(145deg, #2563eb, #1e40af);
    border-radius: 16px;
    display: flex;
    align-items: center;
    justify-content: center;
    color: white;
    font-weight: 800;
    font-size: 20px;
    letter-spacing: 0.5px;
    text-transform: uppercase;
    box-shadow: 
        0 20px 30px -10px rgba(37, 99, 235, 0.4),
        inset 0 -2px 0 rgba(0,0,0,0.2);
    position: relative;
    transform-style: preserve-3d;
    transition: all 0.4s cubic-bezier(0.175, 0.885, 0.32, 1.275);
    padding: 0 8px;
    white-space: nowrap;
    line-height: 1;
    
    /* انیمیشن نبض طبیعی */
    animation: naturalPulse 2.2s ease-in-out infinite;
    }

    .logo::before {
    content: '';
    position: absolute;
    inset: 0;
    border-radius: 16px;
    background: linear-gradient(145deg, #3b82f6, #1e40af);
    transform: translateZ(-5px);
    filter: blur(8px);
    opacity: 0.5;
    transition: all 0.4s ease;
    z-index: -1;
    }

    .logo::after {
    content: '';
    position: absolute;
    width: 6px;
    height: 6px;
    background: rgba(255, 255, 255, 0.3);
    border-radius: 50%;
    top: 8px;
    right: 8px;
    opacity: 0.5;
    }

    .logo span {
    background: rgba(255, 255, 255, 0.2);
    padding: 2px 6px;
    border-radius: 12px;
    font-size: 10px;
    margin-left: 4px;
    font-weight: 600;
    backdrop-filter: blur(2px);
    }

    .logo:hover {
    transform: translateY(-5px) rotate(2deg);
    box-shadow: 0 30px 40px -10px rgba(37, 99, 235, 0.6);
    background: linear-gradient(145deg, #1e40af, #2563eb);
    animation: none; /* توقف انیمیشن هنگام هاور */
    }

    .logo:hover::before {
    transform: translateZ(-10px);
    filter: blur(12px);
    opacity: 0.7;
    }

    /* انیمیشن نبض طبیعی و زیبا */
    @keyframes naturalPulse {
    0% {
        transform: scale(1);
        box-shadow: 0 20px 30px -10px rgba(37, 99, 235, 0.4);
        filter: brightness(1);
    }
    15% {
        transform: scale(1.02);
        box-shadow: 0 25px 35px -8px rgba(37, 99, 235, 0.7);
        filter: brightness(1.1);
    }
    30% {
        transform: scale(1);
        box-shadow: 0 20px 30px -10px rgba(37, 99, 235, 0.4);
        filter: brightness(1);
    }
    45% {
        transform: scale(1.01);
        box-shadow: 0 22px 32px -9px rgba(37, 99, 235, 0.55);
        filter: brightness(1.05);
    }
    60% {
        transform: scale(1);
        box-shadow: 0 20px 30px -10px rgba(37, 99, 235, 0.4);
        filter: brightness(1);
    }
    100% {
        transform: scale(1);
        box-shadow: 0 20px 30px -10px rgba(37, 99, 235, 0.4);
        filter: brightness(1);
    }
    }

    /* افکت درخشش اضافی برای نبض */
    @keyframes glowPulse {
    0%, 100% {
        opacity: 0.5;
        filter: blur(8px);
    }
    15% {
        opacity: 0.8;
        filter: blur(10px);
    }
    30% {
        opacity: 0.5;
        filter: blur(8px);
    }
    45% {
        opacity: 0.65;
        filter: blur(9px);
    }
    60% {
        opacity: 0.5;
        filter: blur(8px);
    }
    }

    .logo::before {
    animation: glowPulse 2.2s ease-in-out infinite;
    }

    /* نسخه جایگزین با متن دو خطی اگر نیاز بود */
    .logo.multiline {
    flex-direction: column;
    font-size: 16px;
    line-height: 1.2;
    padding: 8px 4px;
    }

    .logo.multiline small {
    font-size: 10px;
    opacity: 0.9;
    font-weight: 400;
    }
  h1{
    color: var(--accent);
    font-size: 24px;
    font-weight: 600;
    margin: 0;
    letter-spacing: -0.02em;
  }
  .muted{
    color: var(--muted-2);
    font-size: 14px;
  }
  .grid{
    display: grid;
    grid-template-columns: 1fr 320px;
    gap: 24px;
  }
  .card{
    background: var(--panel);
    border: 1px solid var(--border-light);
    padding: 20px;
    border-radius: var(--radius);
    box-shadow: var(--card-shadow);
    transition: var(--transition);
  }
  .card:hover {
    box-shadow: var(--hover-shadow);
  }
  #uploadCard.dragover{
    border: 2px dashed var(--accent);
    background: var(--surface-alt);
    box-shadow: var(--hover-shadow);
  }
  .dropzone-hint{
    margin-top: 10px;
    padding: 14px;
    border: 2px dashed var(--border-light);
    border-radius: var(--radius-sm);
    text-align: center;
    font-size: 13px;
    color: var(--muted-2);
    transition: var(--transition);
    pointer-events: none;
  }
  #uploadCard.dragover .dropzone-hint{
    border-color: var(--accent);
    color: var(--accent);
  }
  .card-header{
    display: flex;
    justify-content: space-between;
    align-items: center;
    margin-bottom: 16px;
  }
  .card-title{
    color: var(--accent);
    font-weight: 600;
    font-size: 18px;
    letter-spacing: -0.01em;
  }
  #guideText.guide-collapsed{
    display: none;
  }
  #guideToggleIcon.guide-icon-collapsed{
    transform: rotate(-90deg);
  }
  .small{
    font-size: 13px;
    color: var(--muted-2);
  }
  .btn{
    background: transparent;
    border: 1px solid var(--accent-light);
    color: var(--accent);
    padding: 10px 16px;
    border-radius: var(--radius-sm);
    cursor: pointer;
    font-weight: 500;
    font-size: 14px;
    transition: var(--transition);
    display: inline-flex;
    align-items: center;
    gap: 6px;
  }
  .btn-primary {
    background: var(--accent);
    color: white;
    border: none;
  }
  .btn-primary:hover {
    background: var(--accent-2);
    transform: translateY(-2px);
  }
  .btn:hover{
    transform: translateY(-1px);
    box-shadow: 0 4px 12px rgba(37, 99, 235, 0.2);
  }
  .btn.ghost{
    border-color: var(--border-light);
    color: var(--muted);
  }
  .btn.ghost:hover{
    background: var(--surface-alt);
  }
  .btn.disabled{
    opacity: 0.5;
    pointer-events: none;
    border-color: var(--border-light);
  }
  .progress{
    height: 8px;
    background: var(--surface-alt-2);
    border-radius: 20px;
    overflow: hidden;
    margin-top: 12px;
  }
  .progress-bar{
    height: 100%;
    width: 0%;
    background: linear-gradient(90deg, var(--accent), var(--accent-2));
    transition: width 0.3s ease;
    border-radius: 20px;
  }
  .sd-progress {
    height: 8px;
    background: var(--surface-alt-2);
    border-radius: 20px;
    overflow: hidden;
    margin: 12px 0 8px;
  }
  .sd-progress-bar {
    height: 100%;
    width: 0%;
    background: linear-gradient(90deg, #10b981, #059669);
    transition: width 0.3s ease;
    border-radius: 20px;
  }
  table{
    width: 100%;
    border-collapse: collapse;
    margin-top: 16px;
    font-size: 14px;
  }
  th,td{
    padding: 14px 8px;
    text-align: left;
    border-bottom: 1px solid var(--border-light);
  }
  th{
    color: var(--muted-2);
    font-weight: 500;
    font-size: 13px;
    text-transform: uppercase;
    letter-spacing: 0.03em;
  }
  tbody tr:hover{
    background: var(--surface-alt);
  }
  .actions{
    display: flex;
    gap: 8px;
  }
  .actions button{
    padding: 6px 12px;
    font-size: 12px;
  }
  input[type="text"], input[type="password"], input[type="file"]{
    padding: 10px 14px;
    border-radius: var(--radius-sm);
    border: 1px solid var(--border-light);
    background: var(--input-bg);
    color: var(--muted);
    font-size: 14px;
    transition: var(--transition);
    width: 100%;
  }
  input[type="text"]:focus, input[type="password"]:focus{
    outline: none;
    border-color: var(--accent);
    box-shadow: 0 0 0 3px rgba(37, 99, 235, 0.1);
  }
  .crumbs{
    display: flex;
    gap: 8px;
    align-items: center;
    flex-wrap: wrap;
    margin-top: 12px;
  }
  .crumb{
    background: var(--surface-alt);
    padding: 6px 12px;
    border-radius: 20px;
    font-size: 13px;
    cursor: pointer;
    transition: var(--transition);
  }
  .crumb:hover{
    background: var(--surface-alt-2);
  }
  footer{
    margin-top: 48px;
    text-align: center;
    color: var(--muted-2);
    font-size: 13px;
    padding: 24px 0;
    border-top: 1px solid var(--border-light);
  }
  .settings-icon{
    cursor: pointer;
    padding: 10px;
    border-radius: var(--radius-sm);
    border: 1px solid var(--border-light);
    display: flex;
    align-items: center;
    gap: 8px;
    transition: var(--transition);
  }
  .settings-icon:hover{
    background: var(--surface-alt);
  }
  .modal-backdrop{
    position: fixed;
    inset: 0;
    background: var(--overlay);
    backdrop-filter: blur(4px);
    display: none;
    align-items: center;
    justify-content: center;
    z-index: 3000;
  }
  .modal{
    background: var(--panel);
    padding: 28px;
    border-radius: var(--radius);
    min-width: 400px;
    max-width: 500px;
    box-shadow: 0 25px 50px -12px rgba(0, 0, 0, 0.25);
  }
  .modal h3{
    color: var(--accent);
    margin-top: 0;
    margin-bottom: 24px;
    font-weight: 600;
  }
  .toggle-row{
    display: flex;
    justify-content: space-between;
    align-items: center;
    padding: 16px 0;
    border-bottom: 1px solid var(--border-light);
  }
  .toggle-row:last-child{
    border-bottom: 0;
  }
  .switch{
    position: relative;
    width: 52px;
    height: 28px;
    background: var(--switch-off);
    border-radius: 34px;
    cursor: pointer;
    transition: var(--transition);
  }
  .switch.on{
    background: var(--accent);
  }
  .switch .knob{
    position: absolute;
    top: 2px;
    left: 2px;
    width: 24px;
    height: 24px;
    border-radius: 50%;
    background: white;
    transition: var(--transition);
    box-shadow: 0 2px 4px rgba(0,0,0,0.2);
  }
  .switch.on .knob{
    left: 26px;
  }
  .switch input{
    display: none;
  }
  /* Tab styles */
  .tab-nav {
    display: flex;
    gap: 8px;
    border-bottom: 1px solid var(--border-light);
    padding-bottom: 8px;
    margin-bottom: 16px;
  }
  .tab-btn {
    background: transparent;
    border: none;
    padding: 8px 16px;
    font-weight: 600;
    font-size: 14px;
    color: var(--muted-2);
    cursor: pointer;
    border-bottom: 3px solid transparent;
    transition: var(--transition);
  }
  .tab-btn.active {
    color: var(--accent);
    border-bottom-color: var(--accent);
  }
  .tab-btn:hover {
    color: var(--muted);
  }
  .tab-content {
    padding-top: 8px;
  }
  @media (max-width: 768px){
    .wrap{
      padding: 16px;
    }
    .grid{
      grid-template-columns: 1fr;
      gap: 16px;
    }
    .modal{
      min-width: 90%;
      margin: 16px;
      padding: 20px;
    }
    .actions{
      flex-wrap: wrap;
    }
  }
  @media (max-width: 480px) {
    .tab-btn {
      font-size: 13px;
      padding: 6px 12px;
    }
    .tab-nav {
      gap: 4px;
    }
  }
  /* ===================== TASK MANAGER ===================== */
  :root{
    --tm-green:#10b981;
    --tm-amber:#f59e0b;
    --tm-red:#ef4444;
    --tm-violet:#8b5cf6;
  }
  /* Main view switcher (Files / Task Manager / My Tasks) */
  .view-tabs{
    display:flex; gap:6px; margin:0 0 22px; padding:6px;
    background:var(--panel); border:1px solid var(--border-light);
    border-radius:var(--radius); box-shadow:var(--card-shadow);
    width:fit-content; max-width:100%; overflow-x:auto;
  }
  .view-tab{
    background:transparent; border:none; color:var(--muted-2);
    font-weight:600; font-size:14px; font-family:inherit;
    padding:10px 18px; border-radius:var(--radius-sm); cursor:pointer;
    transition:var(--transition); display:inline-flex; align-items:center; gap:8px; white-space:nowrap;
  }
  .view-tab:hover{ background:var(--surface-alt); color:var(--muted); }
  .view-tab.active{ background:var(--accent); color:#fff; box-shadow:0 6px 14px -4px rgba(37,99,235,.5); }
  .tm-badge{
    background:var(--tm-red); color:#fff; border-radius:20px;
    font-size:11px; font-weight:700; padding:1px 7px; min-width:20px;
    text-align:center; line-height:1.55;
  }
  .tm-badge.amber{ background:var(--tm-amber); }

  /* Sub navigation inside Task Manager */
  .tm-subnav{ display:flex; gap:6px; border-bottom:1px solid var(--border-light); margin-bottom:18px; overflow-x:auto; }
  .tm-sub{
    background:transparent; border:none; padding:8px 16px; font-weight:600; font-size:14px;
    color:var(--muted-2); cursor:pointer; border-bottom:3px solid transparent;
    transition:var(--transition); font-family:inherit; white-space:nowrap;
  }
  .tm-sub:hover{ color:var(--muted); }
  .tm-sub.active{ color:var(--accent); border-bottom-color:var(--accent); }

  /* Hero + stats */
  .tm-hero{
    display:flex; gap:20px; align-items:center; flex-wrap:wrap;
    background:linear-gradient(135deg, rgba(37,99,235,.10), rgba(16,185,129,.10));
    border:1px solid var(--border-light); border-radius:var(--radius);
    padding:18px 22px; margin-bottom:16px;
  }
  .tm-ring{
    width:88px; height:88px; border-radius:50%; flex-shrink:0; display:grid; place-items:center;
    background:conic-gradient(var(--tm-green) calc(var(--p) * 1%), var(--surface-alt-2) 0);
  }
  .tm-ring span{
    width:66px; height:66px; border-radius:50%; background:var(--panel);
    display:grid; place-items:center; font-weight:700; font-size:19px; color:var(--muted);
  }
  .tm-stats{ display:grid; grid-template-columns:repeat(auto-fit,minmax(130px,1fr)); gap:12px; margin-bottom:18px; }
  .tm-stat{ background:var(--surface-alt); border:1px solid var(--border-light); border-radius:var(--radius-sm); padding:14px 16px; }
  .tm-stat .n{ font-size:26px; font-weight:700; color:var(--muted); line-height:1.1; }
  .tm-stat .l{ font-size:12px; color:var(--muted-2); margin-top:4px; text-transform:uppercase; letter-spacing:.03em; }
  .tm-stat.green .n{ color:var(--tm-green); }
  .tm-stat.amber .n{ color:var(--tm-amber); }
  .tm-stat.red .n{ color:var(--tm-red); }
  .tm-stat.blue .n{ color:var(--accent); }

  /* Progress bar (done = green, in progress = amber, rest = grey) */
  .tm-bar{ height:8px; background:var(--surface-alt-2); border-radius:20px; overflow:hidden; display:flex; margin:8px 0; }
  .tm-bar.lg{ height:12px; }
  .tm-bar .seg{ height:100%; transition:width .4s ease; }
  .tm-bar .seg.done{ background:linear-gradient(90deg,#10b981,#059669); }
  .tm-bar .seg.prog{ background:var(--tm-amber); }

  /* Panels / layout */
  .tm-cols{ display:grid; grid-template-columns:1.4fr 1fr; gap:16px; }
  .tm-panel{ background:var(--panel); border:1px solid var(--border-light); border-radius:var(--radius); padding:16px; margin-bottom:16px; }
  .tm-panel h4{ margin:0 0 12px; color:var(--accent); font-size:15px; font-weight:600; }
  .tm-prow{ padding:10px 8px; border-radius:var(--radius-sm); cursor:pointer; transition:var(--transition); }
  .tm-prow:hover{ background:var(--surface-alt); }
  .tm-prow-top{ display:flex; align-items:center; gap:8px; }
  .tm-prow-top strong{ flex:1; min-width:0; overflow:hidden; text-overflow:ellipsis; white-space:nowrap; color:var(--muted); }
  .tm-pct{ font-weight:700; color:var(--accent); font-size:14px; }
  .tm-dot{ width:10px; height:10px; border-radius:50%; flex-shrink:0; display:inline-block; }

  /* Project cards */
  .tm-grid{ display:grid; grid-template-columns:repeat(auto-fill,minmax(300px,1fr)); gap:16px; }
  .tm-pcard{
    position:relative; background:var(--panel); border:1px solid var(--border-light);
    border-radius:var(--radius); padding:20px 18px 14px; box-shadow:var(--card-shadow);
    transition:var(--transition); cursor:pointer; overflow:hidden; display:flex; flex-direction:column; gap:6px;
  }
  .tm-pcard::before{ content:''; position:absolute; inset:0 0 auto 0; height:4px; background:var(--pc, var(--accent)); }
  .tm-pcard:hover{ transform:translateY(-2px); box-shadow:var(--hover-shadow); }
  .tm-ptitle{ font-weight:700; font-size:16px; color:var(--muted); word-break:break-word; }
  .tm-pct-big{ font-size:24px; font-weight:800; color:var(--pc, var(--accent)); line-height:1; }
  .tm-pdesc{
    font-size:13px; color:var(--muted-2); min-height:18px;
    display:-webkit-box; -webkit-line-clamp:2; -webkit-box-orient:vertical; overflow:hidden;
  }
  .tm-pfoot{ display:flex; align-items:center; justify-content:space-between; gap:8px; margin-top:6px; flex-wrap:wrap; }
  .tm-pactions{ display:flex; gap:6px; }

  /* Chips */
  .tm-chip{
    display:inline-flex; align-items:center; gap:4px; padding:2px 9px; border-radius:20px;
    font-size:12px; font-weight:600; background:var(--surface-alt); color:var(--muted-2);
    border:1px solid var(--border-light); white-space:nowrap;
  }
  .tm-chip.green{ background:rgba(16,185,129,.13); color:var(--tm-green); border-color:rgba(16,185,129,.35); }
  .tm-chip.amber{ background:rgba(245,158,11,.13); color:var(--tm-amber); border-color:rgba(245,158,11,.35); }
  .tm-chip.red{ background:rgba(239,68,68,.12); color:var(--tm-red); border-color:rgba(239,68,68,.35); }
  .tm-chip.blue{ background:rgba(37,99,235,.12); color:var(--accent); border-color:rgba(37,99,235,.35); }
  .tm-chip.violet{ background:rgba(139,92,246,.12); color:var(--tm-violet); border-color:rgba(139,92,246,.35); }
  .tm-new{ background:var(--tm-red); color:#fff; font-size:10px; font-weight:700; padding:1px 6px; border-radius:10px; margin-inline-start:6px; }

  /* Avatars */
  .tm-av{
    width:26px; height:26px; border-radius:50%; display:inline-grid; place-items:center;
    color:#fff; font-size:12px; font-weight:700; flex-shrink:0; border:2px solid var(--panel);
  }
  .tm-avs{ display:inline-flex; }
  .tm-avs .tm-av + .tm-av{ margin-inline-start:-8px; }

  /* Toolbar + segmented control */
  .tm-toolbar{ display:flex; gap:10px; flex-wrap:wrap; align-items:center; margin-bottom:14px; }
  .tm-toolbar .tm-input{ flex:1; min-width:180px; }
  .tm-toolbar .tm-select{ width:auto; min-width:140px; }
  .tm-seg{ display:inline-flex; border:1px solid var(--border-light); border-radius:var(--radius-sm); overflow:hidden; }
  .tm-seg button{
    background:transparent; border:none; padding:9px 14px; font-size:13px; font-weight:600;
    color:var(--muted-2); cursor:pointer; font-family:inherit;
  }
  .tm-seg button.on{ background:var(--accent); color:#fff; }

  /* Inputs */
  .tm-input, .tm-select, .tm-textarea{
    width:100%; padding:10px 14px; border-radius:var(--radius-sm);
    border:1px solid var(--border-light); background:var(--input-bg); color:var(--muted);
    font-size:14px; font-family:inherit; transition:var(--transition);
  }
  .tm-input:focus, .tm-select:focus, .tm-textarea:focus{
    outline:none; border-color:var(--accent); box-shadow:0 0 0 3px rgba(37,99,235,.12);
  }
  .tm-textarea{ resize:vertical; min-height:72px; }
  .tm-select.mini{ padding:6px 10px; font-size:12px; width:auto; }
  .tm-field{ margin-bottom:14px; }
  .tm-label{ display:block; font-size:13px; font-weight:600; color:var(--muted); margin-bottom:6px; }
  .tm-row2{ display:grid; grid-template-columns:1fr 1fr; gap:12px; }
  .tm-modal{ min-width:0 !important; width:min(540px,94vw); max-width:94vw !important; max-height:90vh; overflow-y:auto; }
  .tm-swatches{ display:flex; gap:8px; flex-wrap:wrap; }
  .tm-sw{ width:28px; height:28px; border-radius:50%; cursor:pointer; border:3px solid var(--panel); box-shadow:0 0 0 1px var(--border-light); transition:var(--transition); }
  .tm-sw.sel{ box-shadow:0 0 0 3px var(--accent); }
  .tm-assignees{ display:flex; flex-wrap:wrap; gap:8px; max-height:160px; overflow-y:auto; }
  .tm-asg{
    display:inline-flex; align-items:center; gap:8px; padding:5px 12px 5px 5px;
    border:1px solid var(--border-light); border-radius:30px; cursor:pointer;
    background:var(--surface-alt); font-size:13px; user-select:none; transition:var(--transition);
  }
  .tm-asg input{ display:none; }
  .tm-asg.on{ border-color:var(--accent); background:rgba(37,99,235,.14); color:var(--accent); font-weight:600; }

  /* Task rows */
  .tm-task{
    display:grid; grid-template-columns:auto 1fr auto; gap:12px; align-items:center;
    padding:12px 14px; border:1px solid var(--border-light);
    border-inline-start:4px solid var(--tc, var(--border-light));
    border-radius:var(--radius-sm); background:var(--panel); margin-bottom:8px; transition:var(--transition);
  }
  .tm-task:hover{ box-shadow:0 6px 16px -8px rgba(0,0,0,.25); }
  .tm-task.is-done .tm-ttitle{ text-decoration:line-through; color:var(--muted-2); }
  .tm-task.is-done{ opacity:.85; }
  .tm-ttitle{ font-weight:600; color:var(--muted); word-break:break-word; }
  .tm-tmain{ min-width:0; }
  .tm-meta{ display:flex; flex-wrap:wrap; gap:6px; align-items:center; margin-top:6px; }
  .tm-note{ margin-top:6px; padding:6px 10px; background:var(--surface-alt); border-radius:8px; font-size:12px; color:var(--muted-2); }
  .tm-actions{ display:flex; gap:6px; align-items:center; flex-wrap:wrap; justify-content:flex-end; }
  .tm-check{
    width:26px; height:26px; border-radius:50%; border:2px solid var(--switch-off); background:transparent;
    color:#fff; font-weight:700; cursor:pointer; display:grid; place-items:center; font-size:14px; padding:0;
    transition:var(--transition);
  }
  .tm-check:hover{ border-color:var(--tm-green); }
  .tm-check.in_progress{ border-color:var(--tm-amber); box-shadow:inset 0 0 0 5px var(--panel), inset 0 0 0 20px var(--tm-amber); }
  .tm-check.done{ background:var(--tm-green); border-color:var(--tm-green); }
  .tm-ib{
    background:transparent; border:1px solid var(--border-light); color:var(--muted);
    border-radius:8px; padding:5px 10px; cursor:pointer; font-size:13px; font-family:inherit; transition:var(--transition);
  }
  .tm-ib:hover{ background:var(--surface-alt); border-color:var(--accent-light); }
  .tm-ib.danger:hover{ border-color:var(--tm-red); color:var(--tm-red); }
  .tm-ib.ok{ background:var(--tm-green); border-color:var(--tm-green); color:#fff; }
  .tm-ib.ok:hover{ filter:brightness(1.08); background:var(--tm-green); }

  /* Board */
  .tm-board{ display:grid; grid-template-columns:repeat(3, minmax(0,1fr)); gap:14px; }
  .tm-col{ background:var(--surface-alt); border-radius:var(--radius-sm); padding:10px; min-height:120px; }
  .tm-col h5{ margin:2px 4px 10px; font-size:13px; color:var(--muted); display:flex; justify-content:space-between; }
  .tm-bcard{ background:var(--panel); border:1px solid var(--border-light); border-inline-start:4px solid var(--tc, var(--border-light)); border-radius:10px; padding:10px 12px; margin-bottom:8px; }

  /* Feed */
  .tm-feed-item{ display:flex; gap:10px; padding:10px 0; border-bottom:1px solid var(--border-light); font-size:13px; color:var(--muted); }
  .tm-feed-item:last-child{ border-bottom:0; }
  .tm-feed-item .ic{ font-size:16px; line-height:1.4; }
  .tm-feed-item .when{ color:var(--muted-2); font-size:11px; margin-top:2px; }
  .tm-att{ display:flex; gap:10px; align-items:center; padding:8px 4px; border-bottom:1px solid var(--border-light); font-size:13px; cursor:pointer; }
  .tm-att:last-child{ border-bottom:0; }

  /* Client cards (admin) */
  .tm-ccard{ background:var(--panel); border:1px solid var(--border-light); border-radius:var(--radius); margin-bottom:12px; overflow:hidden; }
  .tm-chead{ display:flex; gap:14px; align-items:center; padding:14px 16px; cursor:pointer; flex-wrap:wrap; }
  .tm-chead:hover{ background:var(--surface-alt); }
  .tm-cbody{ padding:4px 16px 14px; border-top:1px solid var(--border-light); }
  .tm-crow{ display:flex; gap:10px; align-items:center; padding:8px 0; border-bottom:1px dashed var(--border-light); font-size:13px; cursor:pointer; flex-wrap:wrap; }
  .tm-crow:last-child{ border-bottom:0; }

  /* Detail header */
  .tm-dhead{ position:relative; border:1px solid var(--border-light); border-radius:var(--radius); padding:18px 20px; margin-bottom:16px; background:var(--panel); overflow:hidden; }
  .tm-dhead::before{ content:''; position:absolute; inset:0 0 auto 0; height:5px; background:var(--pc, var(--accent)); }

  .tm-empty{ text-align:center; padding:36px 16px; color:var(--muted-2); }
  .tm-empty .ic{ font-size:42px; margin-bottom:8px; }
  .tm-group-h{ display:flex; align-items:center; gap:8px; margin:18px 0 10px; font-weight:700; color:var(--muted); }
  .tm-filters{ display:flex; gap:8px; flex-wrap:wrap; margin:14px 0; }
  .tm-fchip{
    border:1px solid var(--border-light); background:var(--surface-alt); color:var(--muted-2);
    border-radius:20px; padding:6px 14px; font-size:13px; font-weight:600; cursor:pointer; font-family:inherit; transition:var(--transition);
  }
  .tm-fchip.on{ background:var(--accent); color:#fff; border-color:var(--accent); }
  .tm-toast{
    position:fixed; bottom:24px; left:50%; transform:translateX(-50%) translateY(20px); opacity:0;
    background:var(--muted); color:var(--panel); padding:10px 18px; border-radius:30px; font-size:14px; font-weight:600;
    z-index:5000; transition:all .3s ease; pointer-events:none; box-shadow:0 10px 25px -8px rgba(0,0,0,.4);
  }
  .tm-toast.show{ opacity:1; transform:translateX(-50%) translateY(0); }

  @media (max-width: 900px){
    .tm-cols{ grid-template-columns:1fr; }
  }
  @media (max-width: 768px){
    .tm-board{ grid-template-columns:1fr; }
  }
  @media (max-width: 600px){
    .tm-task{ grid-template-columns:auto 1fr; }
    .tm-task .tm-actions{ grid-column:1 / -1; justify-content:flex-start; }
    .tm-row2{ grid-template-columns:1fr; }
    .view-tab{ padding:9px 12px; font-size:13px; }
  }
</style>
</head>
<body>
<div class="wrap">
  <header>
    <div class="logo-area">
      <div class="logo">Byte Box</div>
      <h1 data-i18n="file_manager">File Manager</h1>
    </div>
    <div style="display:flex;gap:12px;align-items:center">
      <!-- Shown only for a logged-in Client session: displays their username -->
      <div id="currentUserBadge" class="muted" style="display:none;padding:6px 12px;"></div>
      <button id="langToggle" class="btn ghost" onclick="applyLanguage(currentLang==='fa'?'en':'fa')" style="padding:6px 12px">FA</button>
      <button id="themeToggle" class="btn ghost" onclick="toggleTheme()" style="padding:6px 12px" title="Dark mode">🌙</button>
      <div id="settingsIcon" class="settings-icon" title="Settings">
        <span>⚙️</span> <span data-i18n="settings">Settings</span>
      </div>
      <!-- Client Login Button -->
      <button id="clientLoginBtn" class="btn ghost" onclick="openClientLogin()" style="padding:6px 12px" data-i18n="client_login">Client Login</button>
      <!-- Admin/Device Logout Button (mandatory Login Page session) -->
      <button id="mainLogoutBtn" class="btn ghost" style="padding:6px 12px; display:none" data-i18n="logout">Logout</button>
      <div class="muted" id="mountStatus"></div>
    </div>
  </header>

  <!-- Settings modal -->
  <div id="settingsModal" class="modal-backdrop" onclick="if(event.target===this) closeSettings()">
    <div class="modal">
      <!-- Login Section -->
      <div id="loginSection">
        <h3 data-i18n="login_required">Login Required</h3>
        <input type="text" id="loginUser" data-i18n="username" placeholder="Username" style="margin-bottom:12px">
        <div style="position:relative; margin-bottom:16px">
          <input type="password" id="loginPass" data-i18n="password" placeholder="Password">
          <span id="togglePass" style="position:absolute; right:12px; top:50%; transform:translateY(-50%); cursor:pointer; color:var(--muted-2)">👁️</span>
        </div>
        <div style="display:flex; justify-content:flex-end">
          <button class="btn btn-primary" id="loginBtn" data-i18n="login">Login</button>
        </div>
      </div>

      <!-- Settings Section -->
      <div id="settingsSection" style="display:none">
        <h3 data-i18n="access_settings">Access Settings</h3>
        <div class="small" style="margin-bottom:16px" data-i18n="configure_behavior">Configure file manager behavior</div>

        <!-- Tab Navigation -->
        <div class="tab-nav">
          <button class="tab-btn active" data-tab="tabAccess" data-i18n="access">Access</button>
          <button class="tab-btn" data-tab="tabNetwork" data-i18n="network">Network</button>
          <button class="tab-btn" data-tab="tabClients" data-i18n="clients">Clients</button>
          <button class="tab-btn" data-tab="tabGuest" data-i18n="guest_tab">Guest</button>
        </div>

        <!-- Tab: Access Settings -->
        <div id="tabAccess" class="tab-content">
          <div class="toggle-row">
            <div><strong data-i18n="allow_upload">Allow Upload</strong></div>
            <label class="switch" id="switch_upload"><input type="checkbox" id="opt_upload"><div class="knob"></div></label>
          </div>

          <div class="toggle-row">
            <div><strong data-i18n="allow_download">Allow Download</strong></div>
            <label class="switch" id="switch_download"><input type="checkbox" id="opt_download"><div class="knob"></div></label>
          </div>
          
          <div class="toggle-row">
            <div><strong data-i18n="show_files_when_disabled">Show files when download disabled</strong></div>
            <label class="switch" id="switch_show_files_when_disabled"><input type="checkbox" id="opt_show_files_when_disabled"><div class="knob"></div></label>
          </div>

          <div class="toggle-row">
            <div><strong data-i18n="allow_rename">Allow Rename</strong></div>
            <label class="switch" id="switch_rename"><input type="checkbox" id="opt_rename"><div class="knob"></div></label>
          </div>

          <div class="toggle-row">
            <div><strong data-i18n="allow_delete">Allow Delete</strong></div>
            <label class="switch" id="switch_delete"><input type="checkbox" id="opt_delete"><div class="knob"></div></label>
          </div>

          <div class="toggle-row">
            <div><strong data-i18n="allow_mkdir">Allow Create Folder</strong></div>
            <label class="switch" id="switch_mkdir"><input type="checkbox" id="opt_mkdir"><div class="knob"></div></label>
          </div>

          <div class="toggle-row">
            <div><strong data-i18n="allow_multiselect">Allow Multi-Select</strong></div>
            <label class="switch" id="switch_multiselect"><input type="checkbox" id="opt_multiselect"><div class="knob"></div></label>
          </div>

          <div class="toggle-row">
            <div><strong data-i18n="allow_search">Allow File Search</strong></div>
            <label class="switch" id="switch_search"><input type="checkbox" id="opt_search"><div class="knob"></div></label>
          </div>

          <div class="toggle-row">
            <div><strong data-i18n="allow_client_calls">Allow clients to start calls</strong></div>
            <label class="switch" id="switch_client_calls"><input type="checkbox" id="opt_client_calls"><div class="knob"></div></label>
          </div>
        </div>

        <!-- Tab: Network Settings -->
        <div id="tabNetwork" class="tab-content" style="display:none;">
          <div style="margin-top:0; border-top:none; padding-top:0;">
            <h4 data-i18n="network_mode">Network Mode</h4>
            <div class="toggle-row" style="border-bottom:none; padding:8px 0;">
              <div><strong data-i18n="mode">Mode</strong></div>
              <select id="networkModeSelect" style="min-width:180px; padding:6px 10px; border-radius:var(--radius-sm); border:1px solid var(--border-light); background:var(--input-bg); color:var(--muted);">
                <option value="hotspot" data-i18n="hotspot_mode">Device Hotspot</option>
                <option value="wifi" data-i18n="wifi_mode">Connect to Wi-Fi/Router</option>
              </select>
            </div>
            <div id="hotspotConfig" style="margin-top:12px; padding:12px; background:var(--surface-alt); border-radius:var(--radius-sm);">
              <div class="small" style="margin-bottom:6px;">Hotspot SSID: <span id="currentHotspotSSID">-</span></div>
              <div class="small" style="margin-bottom:6px;">Hotspot Password: <span id="currentHotspotPSK">-</span></div>
              <button class="btn" onclick="document.getElementById('btnHotspotSettings').click()" style="padding:6px 12px; font-size:13px;" data-i18n="configure_hotspot">Configure Hotspot</button>
            </div>
            <div id="wifiConfig" style="margin-top:12px; padding:12px; background:var(--surface-alt); border-radius:var(--radius-sm); display:none;">
              <input type="text" id="wifi_ssid" data-i18n="wifi_ssid" placeholder="Wi-Fi SSID" style="margin-bottom:8px;">
              <div style="position:relative; margin-bottom:8px;">
                <input type="password" id="wifi_psk" data-i18n="wifi_password" placeholder="Wi-Fi Password">
                <span class="toggleWifiPass" style="position:absolute; right:12px; top:50%; transform:translateY(-50%); cursor:pointer; color:var(--muted-2)">👁️</span>
              </div>
              <button id="scanWifiBtn" class="btn" style="padding:6px 12px; font-size:13px;" data-i18n="scan_wifi">Scan for networks</button>
              <div id="wifiScanResults" style="margin-top:8px; max-height:150px; overflow-y:auto; border:1px solid var(--border-light); border-radius:8px; padding:8px; display:none; background:var(--panel);"></div>
            </div>
            <div style="margin-top:12px; padding:10px; background:var(--surface-alt); border-radius:var(--radius-sm);">
              <div class="small" style="margin-bottom:4px;"><strong data-i18n="current_ip">Current Address:</strong> <span id="currentIP">-</span></div>
              <div class="small"><strong data-i18n="network_status">Status:</strong> <span id="networkStatus">-</span></div>
            </div>
            <!-- NEW: Separate Save & Apply Network button -->
            <div style="margin-top:16px; display:flex; justify-content:flex-end;">
              <button class="btn btn-primary" id="saveNetworkBtn" data-i18n="save_network">Save & Apply Network</button>
            </div>
          </div>
        </div>

        <!-- Tab: Clients Management -->
        <div id="tabClients" class="tab-content" style="display:none;">
          <div style="margin-top:0; padding-top:0;">
            <h4 data-i18n="manage_clients">Manage Clients (Users)</h4>
            <div style="margin-bottom:12px;">
              <button class="btn btn-primary" id="addClientBtn" data-i18n="add_client">+ Add Client</button>
            </div>
            <div id="clientsList" style="max-height:300px; overflow-y:auto; border:1px solid var(--border-light); border-radius:var(--radius-sm); padding:8px;">
              <div class="muted" style="text-align:center; padding:12px;" data-i18n="no_clients">No clients created yet.</div>
            </div>
          </div>
        </div>

        <!-- Tab: Guest (no-login) shared folder -->
        <div id="tabGuest" class="tab-content" style="display:none;">
          <h4 data-i18n="guest_title">Guest Access (no login)</h4>
          <div class="small muted" style="margin-bottom:12px;" data-i18n="guest_help">When enabled, a "Guest Files" tab appears on the Login Page. Anyone can upload to / download from the folder you choose below, without a username or password. They can never see anything outside that folder.</div>

          <div class="toggle-row">
            <div><strong data-i18n="guest_enable">Enable guest access</strong></div>
            <label class="switch" id="switch_guest_enabled"><input type="checkbox" id="opt_guest_enabled"><div class="knob"></div></label>
          </div>

          <div class="toggle-row" style="flex-wrap:wrap; gap:8px;">
            <div><strong data-i18n="guest_folder">Guest folder</strong>
              <div class="small muted" id="guestFolderLabel" style="word-break:break-all; direction:ltr;">-</div>
            </div>
            <div style="display:flex; gap:8px;">
              <button class="btn" type="button" id="guestBrowseBtn" data-i18n="browse">Browse…</button>
              <button class="btn ghost" type="button" id="guestClearBtn" data-i18n="guest_clear">Clear</button>
            </div>
          </div>

          <div class="toggle-row">
            <div><strong data-i18n="guest_allow_upload">Guests can upload</strong></div>
            <label class="switch" id="switch_guest_upload"><input type="checkbox" id="opt_guest_upload"><div class="knob"></div></label>
          </div>

          <div class="toggle-row">
            <div><strong data-i18n="guest_allow_download">Guests can download</strong></div>
            <label class="switch" id="switch_guest_download"><input type="checkbox" id="opt_guest_download"><div class="knob"></div></label>
          </div>

          <div style="margin-top:16px; display:flex; justify-content:flex-end;">
            <button class="btn btn-primary" type="button" id="guestSaveBtn" data-i18n="guest_save">Save Guest Settings</button>
          </div>
        </div>

        <!-- Action Buttons -->
        <div style="display:flex;gap:8px;margin:20px 0; flex-wrap:wrap">
          <button class="btn" id="btnLoginSettings" data-i18n="admin_credentials">Admin Login</button>
          <button class="btn" id="btnHotspotSettings" data-i18n="hotspot_settings">Hotspot</button>
          <button class="btn" id="btnActivityLog" data-i18n="activity_log">Activity Log</button>
          <button class="btn" id="btnCheckUpdate" data-i18n="check_update">Update</button>
        </div>

        <div style="display:flex;gap:8px; justify-content:flex-end">
          <button class="btn ghost" onclick="closeSettings()" data-i18n="cancel">Cancel</button>
          <button class="btn btn-primary" id="saveSettingsBtn" data-i18n="save_apply">Save & Apply</button>
        </div>
      </div>
    </div>
  </div>

  <!-- Client Login Modal -->
  <div id="clientLoginModal" class="modal-backdrop" onclick="if(event.target===this) closeClientLogin()">
    <div class="modal">
      <h3 data-i18n="client_login">Client Login</h3>
      <input type="text" id="clientLoginUser" data-i18n="username" placeholder="Username" style="margin-bottom:12px">
      <div style="position:relative; margin-bottom:16px">
        <input type="password" id="clientLoginPass" data-i18n="password" placeholder="Password">
        <span id="toggleClientPass" style="position:absolute; right:12px; top:50%; transform:translateY(-50%); cursor:pointer; color:var(--muted-2)">👁️</span>
      </div>
      <div style="display:flex; justify-content:flex-end; gap:8px;">
        <button class="btn ghost" onclick="closeClientLogin()" data-i18n="cancel">Cancel</button>
        <button class="btn btn-primary" id="clientLoginSubmitBtn" data-i18n="login">Login</button>
      </div>
    </div>
  </div>

  <!-- Add/Edit Client Modal -->
  <div id="clientEditModal" class="modal-backdrop" onclick="if(event.target===this) closeClientEdit()">
    <div class="modal" style="min-width:450px;">
      <h3 id="clientEditTitle" data-i18n="add_client">Add Client</h3>
      <input type="text" id="clientEditUsername" data-i18n="username" placeholder="Username" style="margin-bottom:12px">
      <div style="position:relative; margin-bottom:12px;">
        <input type="password" id="clientEditPassword" data-i18n="password" placeholder="New password (leave blank to keep existing)">
        <span id="toggleEditPass" style="position:absolute; right:12px; top:50%; transform:translateY(-50%); cursor:pointer; color:var(--muted-2)">👁️</span>
      </div>
      <div style="margin:12px 0;">
        <strong data-i18n="permissions">Permissions</strong>
        <div style="display:grid; grid-template-columns:1fr 1fr; gap:6px 12px; margin-top:6px;">
          <label><input type="checkbox" id="edit_allow_upload" checked> Upload</label>
          <label><input type="checkbox" id="edit_allow_download" checked> Download</label>
          <label><input type="checkbox" id="edit_allow_rename" checked> Rename</label>
          <label><input type="checkbox" id="edit_allow_delete" checked> Delete</label>
          <label><input type="checkbox" id="edit_allow_mkdir" checked> Create Folder</label>
          <label><input type="checkbox" id="edit_allow_multiselect" checked> Multi-Select</label>
          <label><input type="checkbox" id="edit_allow_search" checked> File Search</label>
          <!-- NEW: Show files when download disabled -->
          <label><input type="checkbox" id="edit_allow_show_files_when_disabled" checked> Show files when download disabled</label>
          <label><input type="checkbox" id="edit_allow_call" checked> Start calls</label>
        </div>
      </div>
      <div style="margin:12px 0;">
        <strong data-i18n="restricted_folder">Restricted Folders</strong>
        <div class="small muted" style="margin:4px 0 8px;" data-i18n="restricted_folder_help">If set, this client can only see/upload/download inside these folders (and their subfolders). Add one folder for a single restriction, or several folders to give this client access to exactly those folders.</div>
        <div id="clientEditRootFoldersList" style="display:flex; flex-direction:column; gap:6px; margin-bottom:8px;">
          <div class="muted small" id="clientEditRootFoldersEmpty" data-i18n="restricted_folder_none">Full USB access (no restriction)</div>
        </div>
        <div style="display:flex; gap:6px; align-items:center;">
          <button class="btn btn-sm" id="clientEditBrowseFolderBtn" type="button" data-i18n="add_folder">+ Add Folder…</button>
          <button class="btn btn-sm" id="clientEditClearFolderBtn" type="button" title="Full access" data-i18n="clear">Clear All</button>
        </div>
      </div>
      <div style="margin:12px 0;">
        <strong data-i18n="quota_title">Upload space (quota)</strong>
        <div class="small muted" style="margin:4px 0 8px;" data-i18n="quota_help">Space this client may use for uploads on the connected memory.</div>
        <div class="small" id="quotaDeviceInfo" style="margin-bottom:6px;"></div>
        <div style="display:flex; gap:6px; align-items:center;">
          <input type="number" id="clientQuotaValue" min="0" step="any" placeholder="100+" style="flex:1; min-width:0;">
          <select id="clientQuotaUnit" style="padding:6px 8px; border-radius:var(--radius-sm); border:1px solid var(--border-light); background:var(--input-bg); color:var(--muted);">
            <option value="MB">MB</option>
            <option value="GB">GB</option>
          </select>
          <button class="btn btn-sm" id="clientQuotaClearBtn" type="button" data-i18n="quota_clear">No upload space</button>
        </div>
        <div class="small muted" id="clientQuotaUsage" style="margin-top:6px;"></div>
      </div>
      <div style="display:flex; justify-content:flex-end; gap:8px; margin-top:16px;">
        <button class="btn ghost" onclick="closeClientEdit()" data-i18n="cancel">Cancel</button>
        <button class="btn btn-primary" id="clientEditSaveBtn" data-i18n="save">Save</button>
      </div>
    </div>
  </div>

  <!-- Folder Picker Modal (used by Client Edit to choose a restricted folder) -->
  <div id="folderPickerModal" class="modal-backdrop" onclick="if(event.target===this) closeFolderPicker()">
    <div class="modal" style="min-width:420px;">
      <h3 data-i18n="choose_folder">Choose Folder</h3>
      <div class="small muted" id="folderPickerPath" style="margin-bottom:8px; word-break:break-all;">/</div>
      <div id="folderPickerList" style="max-height:280px; overflow-y:auto; border:1px solid var(--border-light); border-radius:var(--radius-sm); padding:6px; margin-bottom:12px;">
        <div class="muted" style="padding:8px;">Loading…</div>
      </div>
      <div style="display:flex; justify-content:space-between; gap:8px;">
        <button class="btn" id="folderPickerUpBtn" type="button" data-i18n="up_one_level">⬆ Up</button>
        <div style="display:flex; gap:8px;">
          <button class="btn ghost" onclick="closeFolderPicker()" data-i18n="cancel">Cancel</button>
          <button class="btn btn-primary" id="folderPickerSelectBtn" type="button" data-i18n="select_this_folder">Add This Folder</button>
        </div>
      </div>
    </div>
  </div>

  <!-- Login Settings Modal -->
  <div id="loginSettingsModal" class="modal-backdrop" onclick="if(event.target===this) closeLoginSettings()">
    <div class="modal">
      <h3 data-i18n="admin_credentials">Admin Credentials</h3>
      <input type="text" id="newAdminUser" data-i18n="username" placeholder="Username" style="margin-bottom:12px">
      <div style="position:relative; margin-bottom:20px">
        <input type="password" id="newAdminPass" data-i18n="password" placeholder="Password">
        <span id="toggleNewAdminPass" style="position:absolute; right:12px; top:50%; transform:translateY(-50%); cursor:pointer">👁️</span>
      </div>
      <div style="display:flex; gap:8px; justify-content:flex-end">
        <button class="btn ghost" onclick="closeLoginSettings()" data-i18n="cancel">Cancel</button>
        <button class="btn btn-primary" id="saveLoginBtn" data-i18n="save">Save</button>
      </div>
    </div>
  </div>

  <!-- Hotspot Settings Modal -->
  <div id="hotspotSettingsModal" class="modal-backdrop" onclick="if(event.target===this) closeHotspotSettings()">
    <div class="modal">
      <h3 data-i18n="hotspot_settings">Hotspot Settings</h3>
      <input type="text" id="hotspot_ssid" data-i18n="ssid" placeholder="SSID" style="margin-bottom:12px">
      <div style="position:relative; margin-bottom:20px">
        <input type="password" id="hotspot_psk" data-i18n="hotspot_password_placeholder" placeholder="Password (min 8 chars)">
        <span id="toggleHotspotPass" style="position:absolute; right:12px; top:50%; transform:translateY(-50%); cursor:pointer">👁️</span>
      </div>
      <div style="display:flex; gap:8px; justify-content:flex-end">
        <button class="btn ghost" onclick="closeHotspotSettings()" data-i18n="cancel">Cancel</button>
        <button class="btn btn-primary" id="saveHotspotBtn" data-i18n="save">Save</button>
      </div>
    </div>
  </div>

  <!-- Update Modal -->
  <div id="updateModal" class="modal-backdrop" onclick="if(event.target===this) closeUpdateModal()">
    <div class="modal">
      <h3 data-i18n="check_update">Check for Update</h3>
      <input type="text" id="update_ssid" data-i18n="wifi_ssid" placeholder="Wi-Fi SSID" style="margin-bottom:12px">
      <div style="position:relative; margin-bottom:20px">
        <input type="password" id="update_psk" data-i18n="wifi_password" placeholder="Wi-Fi Password">
        <span id="togglewifiPass" style="position:absolute; right:12px; top:50%; transform:translateY(-50%); cursor:pointer">👁️</span>
      </div>
      <div style="display:flex; gap:8px; justify-content:flex-end">
        <button class="btn ghost" onclick="closeUpdateModal()" data-i18n="cancel">Cancel</button>
        <button class="btn btn-primary" id="doCheckUpdateBtn" data-i18n="connect_check">Connect & Check</button>
      </div>
    </div>
  </div>

  <!-- Upload conflict modal: shown when an uploaded file's name already exists
       in the current folder, letting the user Replace, Keep Both, or Cancel. -->
  <div id="uploadConflictModal" class="modal-backdrop" onclick="if(event.target===this) resolveUploadConflict('cancel')">
    <div class="modal">
      <h3 data-i18n="file_exists_title">File already exists</h3>
      <div id="uploadConflictText" style="color:var(--muted); margin-bottom:8px; line-height:1.6">--</div>
      <div style="display:flex; gap:8px; justify-content:flex-end; flex-wrap:wrap; margin-top:20px">
        <button class="btn ghost" onclick="resolveUploadConflict('cancel')" data-i18n="cancel">Cancel</button>
        <button class="btn ghost" onclick="resolveUploadConflict('keep')" data-i18n="keep_both">Keep Both</button>
        <button class="btn btn-primary" onclick="resolveUploadConflict('replace')" data-i18n="replace">Replace</button>
      </div>
    </div>
  </div>

  <!-- Main view switcher: Files | Task Manager (admin) | My Tasks (client) -->
  <div class="view-tabs" id="viewTabs" style="display:none">
    <button class="view-tab active" data-view="files"><span>📁</span><span data-i18n="tab_files">Files</span></button>
    <button class="view-tab" data-view="tm" id="viewTabTm" style="display:none"><span>📋</span><span data-i18n="task_manager">Task Manager</span><span class="tm-badge" id="tmTabBadge" style="display:none"></span></button>
    <button class="view-tab" data-view="mytasks" id="viewTabMy" style="display:none"><span>✅</span><span data-i18n="my_tasks">My Tasks</span><span class="tm-badge amber" id="myTabBadge" style="display:none"></span></button>
  </div>

  <div class="grid" id="filesView">
    <!-- Left Column -->
    <div>
      <div class="card" id="uploadCard">
        <div class="card-header">
          <div>
            <div class="card-title" data-i18n="upload_files">Upload Files</div>
            <div class="small" data-i18n="multi_upload_supported">Multi-file upload supported</div>
          </div>
          <div style="display:flex;gap:12px;align-items:center">
            <input id="fileInput" type="file" multiple style="max-width:200px">
            <button id="uploadBtn" class="btn btn-primary" data-i18n="upload">Upload</button>
            <button id="cancelUploadBtn" class="btn ghost" data-i18n="cancel" style="display:none">Cancel</button>
          </div>
        </div>
        <div id="dropzoneHint" class="dropzone-hint" data-i18n="drop_files_hint">Drag & drop files here to upload</div>
        <div id="uploadStatus" class="small"></div>
        <div class="progress"><div class="progress-bar" id="uploadProgress"></div></div>
      </div>

      <div class="card" style="margin-top:24px">
        <div class="card-header">
          <div>
            <div class="card-title" data-i18n="files_folders">Files & Folders</div>
            <div class="small" data-i18n="click_to_download">Click file name to download</div>
          </div>
        </div>

        <div style="display:flex; justify-content:space-between; align-items:center; gap:12px; flex-wrap:wrap">
          <div style="display:flex; align-items:center; gap:12px">
            <button id="backBtn" class="btn ghost" data-i18n="back">⬅ Back</button>
            <div id="breadcrumbs" class="crumbs"></div>
          </div>
          <div style="display:flex; gap:8px; align-items:center">
            <input id="newFolderName" type="text" data-i18n="new_folder_placeholder" placeholder="New folder name" style="width:150px">
            <button id="mkdirBtn" class="btn" data-i18n="create">Create</button>
            <button id="refreshBtn" class="btn ghost" data-i18n="refresh">⟳ Refresh</button>
          </div>
        </div>

        <div style="display:flex; gap:8px; align-items:center; margin-top:12px; flex-wrap:wrap">
          <input id="searchInput" type="text" data-i18n="search_placeholder" placeholder="Search files & folders (in this folder and below)..." style="flex:1; min-width:200px">
          <button id="searchBtn" class="btn" data-i18n="search">🔎 Search</button>
          <button id="clearSearchBtn" class="btn ghost" style="display:none" data-i18n="clear_search">✕ Clear</button>
        </div>
        <div id="searchStatus" class="small" style="display:none; margin-top:6px"></div>

        <!-- نوار ابزار انتخاب چندگانه -->
        <div id="multiSelectBar" style="display: none; margin-top: 16px; padding: 10px; background: var(--surface-alt); border-radius: var(--radius-sm); align-items: center; gap: 12px; flex-wrap: wrap;">
          <span style="font-weight: 500; color: var(--accent);">
            <span id="selectedCount">0</span> <span data-i18n="selected_count">item(s) selected</span>
          </span>
          <div style="display: flex; gap: 8px; margin-left: auto;">
            <button id="selectAllBtn" class="btn ghost" style="padding: 6px 12px;" data-i18n="select_all">Select All</button>
            <button id="deselectAllBtn" class="btn ghost" style="padding: 6px 12px;" data-i18n="deselect_all">Deselect All</button>
            <button id="multiDownloadBtn" class="btn btn-primary" style="padding: 6px 12px;" data-i18n="download_selected">⬇ Download Selected</button>
            <button id="multiDeleteBtn" class="btn" style="padding: 6px 12px; background: #ef4444; color: white; border-color: #ef4444;" data-i18n="delete_selected">🗑 Delete Selected</button>
          </div>
        </div>

        <table id="filesTable">
          <thead>
            <tr>
              <th style="width: 40px;">
                <input type="checkbox" id="selectAllCheckbox" style="cursor: pointer;">
              </th>
              <th data-i18n="name">Name</th>
              <th data-i18n="size">Size</th>
              <th data-i18n="actions">Actions</th>
            </tr>
          </thead>
          <tbody id="filesBody"><tr><td colspan="4" class="muted"><span data-i18n="loading">Loading...</span></td></tr></tbody>
        </table>
      </div>
    </div>

    <!-- Right Column -->
    <div>
      <div class="card">
        <div class="card-header">
          <div class="card-title" data-i18n="usb_info">USB Info</div>
        </div>
        <div id="sdInfo" class="small" style="white-space:pre-line"></div>
        <div class="sd-progress"><div class="sd-progress-bar" id="sdProgressBar"></div></div>
      </div>

      <div class="card" style="margin-top:24px">
        <div class="card-header" id="guideCardHeader" onclick="toggleQuickGuide()" style="cursor:pointer; user-select:none;">
          <div class="card-title" data-i18n="quick_guide">Quick Guide</div>
          <span id="guideToggleIcon" style="color:var(--muted-2); transition:transform 0.2s ease; font-size:14px;">▾</span>
        </div>
        <div class="small" id="guideText">
          <p><strong>📁 Files</strong> — tap a folder to open it, tap a file to download it.</p>
          <p><strong>⬆️ Upload</strong> — drag &amp; drop, or use the Upload button.</p>
          <p><strong>☑️ Multi-select</strong> — use checkboxes to pick several items, then delete or download them together as a zip.</p>
          <p><strong>👤 Clients</strong> — Settings → Clients lets you create a separate login per person/device and choose exactly what each one is allowed to do.</p>
          <p><strong>🔒 Restricted Folders</strong> — while editing a client, tap "+ Add Folder…" to lock that client into one or more folders only.</p>
          <p><strong>📶 Network</strong> — Settings → Network switches the device between its own Hotspot and your home Wi-Fi.</p>
          <p style="margin-top:16px">• SN: BB1005 | VR: 1_23ca4</p>
          <p>Instagram: <a href="https://instagram.com/eleXify.co" target="_blank" style="color:var(--accent); text-decoration:none">@eleXify.co</a></p>
        </div>
      </div>

    </div>
  </div>

  <!-- ===================== TASK MANAGER (admin) ===================== -->
  <div id="tmView" style="display:none">
    <div class="card">
      <div class="card-header" style="flex-wrap:wrap; gap:12px">
        <div>
          <div class="card-title" data-i18n="task_manager">Task Manager</div>
          <div class="small" data-i18n="tm_subtitle">Plan projects, assign tasks to clients and track progress</div>
        </div>
        <div style="display:flex; gap:8px; flex-wrap:wrap">
          <button class="btn ghost" id="tmRefreshBtn" data-i18n="tm_refresh">⟳ Refresh</button>
          <button class="btn btn-primary" id="tmNewProjectBtn" data-i18n="tm_new_project">+ New Project</button>
        </div>
      </div>
      <div class="tm-subnav" id="tmSubnav">
        <button class="tm-sub active" data-sub="overview" data-i18n="tm_overview">Overview</button>
        <button class="tm-sub" data-sub="projects" data-i18n="tm_projects">Projects</button>
        <button class="tm-sub" data-sub="clients" data-i18n="tm_clients">Clients</button>
      </div>
      <div id="tmBody"><div class="muted" style="padding:24px; text-align:center" data-i18n="loading">Loading...</div></div>
    </div>
  </div>

  <!-- ===================== MY TASKS (client) ===================== -->
  <div id="myTasksView" style="display:none">
    <div class="card">
      <div class="card-header" style="flex-wrap:wrap; gap:12px">
        <div>
          <div class="card-title" data-i18n="my_tasks">My Tasks</div>
          <div class="small" data-i18n="tm_my_subtitle">Tasks assigned to you. Update their status when you make progress.</div>
        </div>
        <button class="btn ghost" id="myTasksRefreshBtn" data-i18n="tm_refresh">⟳ Refresh</button>
      </div>
      <div id="myTasksBody"></div>
    </div>
  </div>

  <!-- Project modal -->
  <div id="tmProjectModal" class="modal-backdrop" onclick="if(event.target===this) tmCloseProjectModal()">
    <div class="modal tm-modal">
      <h3 id="tmProjectModalTitle">New Project</h3>
      <div class="tm-field">
        <label class="tm-label" data-i18n="tm_project_name">Project name</label>
        <input class="tm-input" id="tmPName" type="text" maxlength="80">
      </div>
      <div class="tm-field">
        <label class="tm-label" data-i18n="tm_description">Description (optional)</label>
        <textarea class="tm-textarea" id="tmPDesc" maxlength="1000"></textarea>
      </div>
      <div class="tm-row2">
        <div class="tm-field">
          <label class="tm-label" data-i18n="tm_due_date">Due date</label>
          <input class="tm-input" id="tmPDue" type="date">
        </div>
        <div class="tm-field">
          <label class="tm-label" data-i18n="tm_status">Status</label>
          <select class="tm-select" id="tmPStatus"></select>
        </div>
      </div>
      <div class="tm-field">
        <label class="tm-label" data-i18n="tm_color">Color</label>
        <div class="tm-swatches" id="tmPColors"></div>
      </div>
      <div style="display:flex; justify-content:flex-end; gap:8px; margin-top:18px">
        <button class="btn ghost" onclick="tmCloseProjectModal()" data-i18n="cancel">Cancel</button>
        <button class="btn btn-primary" id="tmPSave" data-i18n="save">Save</button>
      </div>
    </div>
  </div>

  <!-- Task modal -->
  <div id="tmTaskModal" class="modal-backdrop" onclick="if(event.target===this) tmCloseTaskModal()">
    <div class="modal tm-modal">
      <h3 id="tmTaskModalTitle">New Task</h3>
      <div class="small" id="tmTaskModalProject" style="margin:-14px 0 16px"></div>
      <div class="tm-field">
        <label class="tm-label" data-i18n="tm_task_title">Task title</label>
        <input class="tm-input" id="tmTTitle" type="text" maxlength="140">
      </div>
      <div class="tm-field">
        <label class="tm-label" data-i18n="tm_description">Description (optional)</label>
        <textarea class="tm-textarea" id="tmTDesc" maxlength="2000"></textarea>
      </div>
      <div class="tm-row2">
        <div class="tm-field">
          <label class="tm-label" data-i18n="tm_priority">Priority</label>
          <select class="tm-select" id="tmTPriority"></select>
        </div>
        <div class="tm-field">
          <label class="tm-label" data-i18n="tm_due_date">Due date</label>
          <input class="tm-input" id="tmTDue" type="date">
        </div>
      </div>
      <div class="tm-field" id="tmTStatusWrap">
        <label class="tm-label" data-i18n="tm_status">Status</label>
        <select class="tm-select" id="tmTStatus"></select>
      </div>
      <div class="tm-field">
        <label class="tm-label" data-i18n="tm_assign_to">Assign to</label>
        <div class="tm-assignees" id="tmTAssignees"></div>
        <select class="tm-select" id="tmTAssigneeSel" style="display:none"></select>
        <div class="small" id="tmTAssignHint" style="margin-top:6px"></div>
      </div>
      <div style="display:flex; justify-content:flex-end; gap:8px; margin-top:18px">
        <button class="btn ghost" onclick="tmCloseTaskModal()" data-i18n="cancel">Cancel</button>
        <button class="btn btn-primary" id="tmTSave" data-i18n="save">Save</button>
      </div>
    </div>
  </div>

  <div class="tm-toast" id="tmToast"></div>

  <footer>
    <span data-i18n="powered_by">powered by eleXify</span>
  </footer>
</div>

<script>
  // ---- Attach the user's own device/browser clock to every outgoing
  // request (as an X-Client-Time header, epoch milliseconds) so server-side
  // logging (e.g. the Activity Log) can be based on the browser's time
  // instead of the Raspberry Pi's system clock. This wraps fetch() and
  // XMLHttpRequest globally so no individual call site needs to change. ----
  (function(){
    var _origFetch = window.fetch;
    if (_origFetch) {
      window.fetch = function(input, init){
        init = init || {};
        try {
          var headers = new Headers(init.headers || {});
          headers.set('X-Client-Time', String(Date.now()));
          init.headers = headers;
        } catch(e){}
        return _origFetch(input, init);
      };
    }
    var _origOpen = XMLHttpRequest.prototype.open;
    XMLHttpRequest.prototype.open = function(){
      var result = _origOpen.apply(this, arguments);
      try { this.setRequestHeader('X-Client-Time', String(Date.now())); } catch(e){}
      return result;
    };
  })();

  // ==================== TRANSLATION SYSTEM ====================
  const TRANSLATIONS = {
      en: {
          file_manager: 'File Manager',
          configure_behavior: 'Configure file manager behavior',
          settings: 'Settings',
          upload_files: 'Upload Files',
          multi_upload_supported: 'Multi-file upload supported',
          drop_files_hint: 'Drag & drop files here to upload',
          upload: 'Upload',
          files_folders: 'Files & Folders',
          click_to_download: 'Click file name to download',
          back: '⬅ Back',
          new_folder_placeholder: 'New folder name',
          create: 'Create',
          refresh: '⟳ Refresh',
          name: 'Name',
          size: 'Size',
          actions: 'Actions',
          loading: 'Loading...',
          empty_folder: 'Empty folder',
          open: 'Open',
          rename: 'Rename',
          delete: 'Delete',
          select_all: 'Select All',
          deselect_all: 'Deselect All',
          download_selected: '⬇ Download Selected',
          delete_selected: '🗑 Delete Selected',
          selected_count: 'item(s) selected',
          folder: 'Folder',
          usb_info: 'USB Info',
          quick_guide: 'Quick Guide',
          guide_text: '<p><strong>📁 Files</strong> — tap a folder to open it, tap a file to download it.</p><p><strong>⬆️ Upload</strong> — drag &amp; drop, or use the Upload button.</p><p><strong>☑️ Multi-select</strong> — use checkboxes to pick several items, then delete or download them together as a zip.</p><p><strong>👤 Clients</strong> — Settings → Clients lets you create a separate login per person/device and choose exactly what each one is allowed to do (upload, download, rename, delete, create folders, search…).</p><p><strong>🔒 Restricted Folders</strong> — while editing a client, tap "+ Add Folder…" to lock that client into one or more folders only; they will never see or reach anything outside those folders.</p><p><strong>📶 Network</strong> — Settings → Network switches the device between its own Hotspot and your Wi-Fi.</p><p style="margin-top:16px">• SN: BB1005 | VR: 1_23ca4</p><p>Instagram: <a href="https://instagram.com/eleXify.co" target="_blank" style="color:var(--accent); text-decoration:none">@eleXify.co</a></p>',
          login_required: 'Login Required',
          username: 'Username',
          password: 'Password',
          login: 'Login',
          access_settings: 'Access Settings',
          admin_credentials: 'Admin Credentials',
          hotspot_settings: 'Hotspot Settings',
          clients: 'Clients',
          check_update: 'Check for Update',
          cancel: 'Cancel',
          save_apply: 'Save & Apply',
          allow_upload: 'Allow Upload',
          allow_download: 'Allow Download',
          allow_rename: 'Allow Rename',
          allow_delete: 'Allow Delete',
          allow_mkdir: 'Allow Create Folder',
          allow_multiselect: 'Allow Multi-Select',
          allow_search: 'Allow File Search',
          allow_client_calls: 'Allow clients to start calls',
          show_files_when_disabled: 'Show files when download disabled',
          activity_log: 'Activity Log',
          todo_list: 'To-Do List',
          my_tasks: 'My Tasks',
          no_tasks_yet: 'No tasks yet',
          task_update_failed: 'Failed to update task',
          search: '🔎 Search',
          clear_search: '✕ Clear',
          search_placeholder: 'Search files & folders (in this folder and below)...',
          search_disabled: 'Search disabled',
          searching: 'Searching...',
          search_results_count: '%s result(s) found',
          no_search_results: 'No matching files or folders',
          search_results_for: 'Search results for "%s"',
          save: 'Save',
          ssid: 'SSID',
          hotspot_password_placeholder: 'Password (min 8 chars)',
          wifi_ssid: 'Wi-Fi SSID',
          wifi_password: 'Wi-Fi Password',
          connect_check: 'Connect & Check',
          powered_by: 'powered by eleXify',
          upload_disabled: 'Upload disabled',
          download_disabled: 'Download disabled',
          delete_disabled: 'Delete disabled',
          rename_disabled: 'Rename disabled',
          mkdir_disabled: 'Create folder disabled',
          multiselect_disabled: 'Multi-select disabled',
          fill_folder_name: 'Enter folder name',
          failed_create_folder: 'Failed to create folder',
          select_files: 'Select files',
          no_items_selected: 'No items selected',
          delete_confirm: 'Delete this item?',
          delete_selected_confirm: 'Delete %s selected item(s)?',
          rename_prompt: 'Enter new name',
          rename_failed: 'Rename failed',
          delete_failed: 'Delete failed',
          upload_failed: 'Upload failed for %s',
          invalid_credentials: 'Invalid credentials',
          login_failed: 'Login failed',
          quota_title: 'Upload space (quota)',
          quota_help: 'Space this client may use for uploads on the connected memory (min 100 MB, max = memory capacity). Empty = no upload. If a different memory is connected, all quotas are removed and must be assigned again.',
          quota_memory: 'Memory',
          quota_free: 'free',
          quota_allocated: 'Assigned',
          quota_assignable: 'Available to assign',
          quota_used: 'Used',
          quota_no_memory: 'No memory connected: connect the memory to assign space.',
          quota_none_msg: 'No upload space assigned yet.',
          quota_min: 'Minimum quota is 100 MB',
          quota_not_assigned: 'No upload space',
          quota_clear: 'No upload space',
          quota_your_space: 'Your upload space',
          quota_blocked_msg: 'Upload is not available: no space is assigned to your account for this memory. Ask the admin.',
          quota_exceeds_msg: 'Not enough upload space left',
          save_failed: 'Save failed',
          admin_saved: 'Admin credentials saved',
          hotspot_saved: 'Hotspot settings saved',
          update_success: 'Update successful - restarting',
          update_failed: 'Update failed: %s',
          update_uptodate: 'Already up to date',
          req_failed: 'Request failed',
          password_length: 'Password must be at least 8 chars',
          ssid_required: 'SSID required',
          username_required: 'Username cannot be empty',
          password_required: 'Password cannot be empty',
          logout: 'Logout',
          file_exists_title: 'File already exists',
          file_exists_msg: 'A file named "%s" already exists in this folder. What would you like to do?',
          replace: 'Replace',
          keep_both: 'Keep Both',
          // new network strings
          network_mode: 'Network Mode',
          mode: 'Mode',
          hotspot_mode: 'Device Hotspot',
          wifi_mode: 'Connect to Wi-Fi/Router',
          configure_hotspot: 'Configure Hotspot',
          scan_wifi: 'Scan for networks',
          current_ip: 'Current Address',
          network_status: 'Status',
          connected: 'Connected',
          disconnected: 'Disconnected',
          fallback_hotspot: 'Hotspot (fallback)',
          wifi_scan_failed: 'Scan failed',
          wifi_saved: 'Wi-Fi settings saved',
          network_mode_saved: 'Network mode saved',
          applying_network: 'Applying network settings...',
          wifi_connect_failed: 'Wi-Fi connection failed, falling back to hotspot',
          no_wifi_ssid: 'Wi-Fi SSID is required',
          access: 'Access',
          network: 'Network',
          save_network: 'Save & Apply Network',
          // new client strings
          client_login: 'Client Login',
          manage_clients: 'Manage Clients (Users)',
          add_client: 'Add Client',
          no_clients: 'No clients created yet.',
          permissions: 'Permissions',
          tasks: 'Tasks',
          no_tasks: 'No tasks',
          tab_files: 'Files',
          task_manager: 'Task Manager',
          tm_subtitle: 'Plan projects, assign tasks to clients and track progress',
          tm_refresh: '⟳ Refresh',
          tm_new_project: '+ New Project',
          tm_new_project_title: 'New Project',
          tm_edit_project: 'Edit Project',
          tm_overview: 'Overview',
          tm_projects: 'Projects',
          tm_clients: 'Clients',
          tm_my_subtitle: 'Tasks assigned to you. Update their status as you make progress.',
          tm_project_name: 'Project name',
          tm_description: 'Description (optional)',
          tm_due_date: 'Due date',
          tm_status: 'Status',
          tm_color: 'Color',
          tm_task_title: 'Task title',
          tm_priority: 'Priority',
          tm_assign_to: 'Assign to',
          tm_assign_hint: 'Select one or more clients. A separate task is created for each selected client, so every client can complete it on their own.',
          tm_unassigned: 'Unassigned',
          tm_deleted_client: '(deleted client)',
          tm_no_clients_hint: 'No clients yet. Create clients in Settings → Clients first.',
          tm_new_task: 'New Task',
          tm_edit_task: 'Edit Task',
          tm_add_task: '+ Add Task',
          tm_edit: 'Edit',
          tm_all: 'All',
          tm_all_clients: 'All clients',
          tm_search: 'Search tasks...',
          tm_search_projects: 'Search projects...',
          tm_list: 'List',
          tm_board: 'Board',
          tm_toggle_done: 'Toggle done',
          tm_back_projects: '← Projects',
          st_todo: 'To Do',
          st_in_progress: 'In Progress',
          st_done: 'Done',
          pr_low: 'Low',
          pr_medium: 'Medium',
          pr_high: 'High',
          pr_urgent: 'Urgent',
          ps_active: 'Active',
          ps_on_hold: 'On hold',
          ps_archived: 'Archived',
          ps_completed: 'Completed',
          pf_all: 'All projects',
          pf_active: 'Active',
          pf_completed: 'Completed',
          pf_on_hold: 'On hold',
          pf_archived: 'Archived',
          tm_overdue: 'Overdue',
          tm_progress: 'Overall progress',
          tm_total_tasks: 'Tasks',
          tm_project_progress: 'Project progress',
          tm_client_workload: 'Client progress',
          tm_no_assigned: 'No tasks assigned yet.',
          tm_needs_attention: 'Needs attention',
          tm_nothing_overdue: 'Nothing is overdue 🎉',
          tm_recent_activity: 'Recent activity',
          tm_no_events: 'No activity yet. Updates from clients will show up here.',
          tm_no_projects: 'No projects yet. Create your first project to get started.',
          tm_no_tasks_in_project: 'This project has no tasks yet.',
          tm_no_match: 'Nothing matches your filters.',
          tm_open_tasks: 'open',
          tm_by_admin: 'Admin',
          tm_new: 'NEW',
          tm_done_of: '{d} of {t} done',
          tm_ev_done: '{u} completed {t} in {p}',
          tm_ev_started: '{u} started {t} in {p}',
          tm_ev_reopened: '{u} reopened {t} in {p}',
          tm_ev_noted: '{u} left a note on {t} in {p}',
          tm_just_now: 'just now',
          tm_min_ago: '{n} min ago',
          tm_hour_ago: '{n} h ago',
          tm_day_ago: '{n} d ago',
          tm_name_required: 'Project name is required',
          tm_title_required: 'Task title is required',
          tm_saved: 'Saved ✓',
          tm_save_failed: 'Save failed',
          tm_delete_project_confirm: 'Delete this project and all of its tasks?',
          tm_delete_task_confirm: 'Delete this task?',
          tm_start: 'Start',
          tm_mark_done: 'Mark as done',
          tm_reopen: 'Reopen',
          tm_add_note: 'Add a note for the admin...',
          tm_note_saved: 'Note saved ✓',
          tm_my_progress: 'My progress',
          tm_no_my_tasks: 'You have no tasks assigned yet.',
          tm_nice_job: 'Great job! Task completed ✓',
          logged_in_as: 'Logged in as',
          // restricted folder (per-client access) strings
          restricted_folder: 'Restricted Folders',
          restricted_folder_help: "If set, this client can only see/upload/download inside these folders (and their subfolders). Add one folder for a single restriction, or several folders to give this client access to exactly those folders.",
          restricted_folder_none: 'Full USB access (no restriction)',
          add_folder: '+ Add Folder…',
          browse: 'Browse…',
          clear: 'Clear All',
          choose_folder: 'Choose Folder',
          up_one_level: '⬆ Up',
          select_this_folder: 'Add This Folder',
          guest_tab: 'Guest',
          guest_title: 'Guest Access (no login)',
          guest_help: 'When enabled, a "Guest Files" tab appears on the Login Page. Anyone can upload to / download from the folder you choose below, without a username or password. They can never see anything outside that folder.',
          guest_enable: 'Enable guest access',
          guest_folder: 'Guest folder',
          guest_no_folder: 'No folder selected',
          guest_clear: 'Clear',
          guest_allow_upload: 'Guests can upload',
          guest_allow_download: 'Guests can download',
          guest_save: 'Save Guest Settings',
          guest_saved: 'Guest settings saved.',
          guest_pick_subfolder: 'Open a folder first (the drive root cannot be used as the guest folder).',
          guest_use_folder: 'Use This Folder'
      },
      fa: {
          file_manager: 'مدیریت فایل',
          settings: 'تنظیمات',
          configure_behavior: 'تنظیم رفتار مدیریت فایل',
          upload_files: 'آپلود فایل',
          multi_upload_supported: 'پشتیبانی از آپلود چند فایل',
          drop_files_hint: 'فایل‌ها را بکشید و اینجا رها کنید',
          upload: 'آپلود',
          files_folders: 'فایل‌ها و پوشه‌ها',
          click_to_download: 'برای دانلود روی نام فایل کلیک کنید',
          back: '⬅ بازگشت',
          new_folder_placeholder: 'نام پوشه جدید',
          create: 'ایجاد',
          refresh: '⟳ تازه‌سازی',
          name: 'نام',
          size: 'حجم',
          actions: 'عملیات',
          loading: 'در حال بارگذاری...',
          empty_folder: 'پوشه خالی است',
          open: 'باز کردن',
          rename: 'تغییر نام',
          delete: 'حذف',
          select_all: 'انتخاب همه',
          deselect_all: 'لغو انتخاب همه',
          download_selected: '⬇ دانلود انتخاب‌ها',
          delete_selected: '🗑 حذف انتخاب‌ها',
          selected_count: 'مورد انتخاب شده',
          folder: 'پوشه',
          usb_info: 'اطلاعات مموری',
          quick_guide: 'راهنمای سریع',
          guide_text: '<p dir="rtl"><strong><span style="display:inline-flex; flex-direction:row-reverse; align-items:center; gap:4px;">فایل‌ها <span>📁</span></span></strong> — روی هر پوشه کلیک کنید تا باز شود، روی هر فایل کلیک کنید تا دانلود شود.</p><p dir="rtl"><strong><span style="display:inline-flex; flex-direction:row-reverse; align-items:center; gap:4px;">آپلود <span>⬆️</span></span></strong> — فایل را بکشید و رها کنید یا از دکمه انتخاب فایل استفاده کنید.</p><p dir="rtl"><strong><span style="display:inline-flex; flex-direction:row-reverse; align-items:center; gap:4px;">انتخاب چندگانه <span>☑️</span></span></strong> — با چک‌باکس چند فایل را انتخاب و همزمان حذف یا به‌صورت زیپ دانلود کنید.</p><p dir="rtl"><strong><span style="display:inline-flex; flex-direction:row-reverse; align-items:center; gap:4px;">کلاینت‌ها <span>👤</span></span></strong> — از مسیر تنظیمات ← کلاینت‌ها می‌توانید برای هر شخص/دستگاه یک ورود جداگانه بسازید و دقیقاً مشخص کنید هرکدام اجازه چه کارهایی (آپلود، دانلود، تغییرنام، حذف، ساخت پوشه، جستجو...) را دارند.</p><p dir="rtl"><strong><span style="display:inline-flex; flex-direction:row-reverse; align-items:center; gap:4px;">پوشه‌های مجاز <span>🔒</span></span></strong> — هنگام ویرایش یک کلاینت، با دکمه «+ افزودن پوشه…» می‌توانید آن کلاینت را به یک یا چند پوشه محدود کنید؛ آن کلاینت هرگز چیزی خارج از آن پوشه‌ها را نمی‌بیند.</p><p dir="rtl"><strong><span style="display:inline-flex; flex-direction:row-reverse; align-items:center; gap:4px;">شبکه <span>📶</span></span></strong> — تنظیمات ← شبکه بین حالت هات‌اسپات خود دستگاه و اتصال به وای‌فای شما قابل تغییر است.</p><p>• SN: BB1005 | VR: 1_23ca4</p><p>Instagram: <a href="https://instagram.com/eleXify.co" target="_blank" style="color:var(--accent); text-decoration:none">@eleXify.co</a></p>',
          login_required: 'ورود الزامی است',
          username: 'نام کاربری',
          password: 'رمز عبور',
          login: 'ورود',
          access_settings: 'تنظیمات دسترسی',
          admin_credentials: 'اطلاعات ورود ادمین',
          hotspot_settings: 'تنظیمات هات‌اسپات',
          clients: 'کلاینت‌ها',
          check_update: 'بررسی به‌روزرسانی',
          cancel: 'انصراف',
          save_apply: 'ذخیره و اعمال',
          allow_upload: 'اجازه آپلود',
          allow_download: 'اجازه دانلود',
          allow_rename: 'اجازه تغییر نام',
          allow_delete: 'اجازه حذف',
          allow_mkdir: 'اجازه ساخت پوشه',
          allow_multiselect: 'اجازه انتخاب چندگانه',
          allow_search: 'اجازه جستجوی فایل',
          allow_client_calls: 'اجازه برقراری تماس برای کلاینت‌ها',
          show_files_when_disabled: 'نمایش فایل‌ها وقتی دانلود غیرفعال است',
          activity_log: 'گزارش فعالیت',
          todo_list: 'لیست کارها',
          my_tasks: 'کارهای من',
          no_tasks_yet: 'هنوز تسکی وجود ندارد',
          task_update_failed: 'به‌روزرسانی تسک ناموفق بود',
          search: '🔎 جستجو',
          clear_search: '✕ پاک کردن',
          search_placeholder: 'جستجوی فایل‌ها و پوشه‌ها (در این پوشه و زیرپوشه‌ها)...',
          search_disabled: 'جستجو غیرفعال است',
          searching: 'در حال جستجو...',
          search_results_count: '%s نتیجه یافت شد',
          no_search_results: 'فایل یا پوشه‌ای یافت نشد',
          search_results_for: 'نتایج جستجو برای "%s"',
          save: 'ذخیره',
          ssid: 'SSID',
          hotspot_password_placeholder: 'رمز عبور (حداقل ۸ کاراکتر)',
          wifi_ssid: 'SSID وای‌فای',
          wifi_password: 'رمز وای‌فای',
          connect_check: 'اتصال و بررسی',
          powered_by: 'powered by eleXify',
          upload_disabled: 'آپلود غیرفعال است',
          download_disabled: 'دانلود غیرفعال است',
          delete_disabled: 'حذف غیرفعال است',
          rename_disabled: 'تغییر نام غیرفعال است',
          mkdir_disabled: 'ساخت پوشه غیرفعال است',
          multiselect_disabled: 'انتخاب چندگانه غیرفعال است',
          fill_folder_name: 'نام پوشه را وارد کنید',
          failed_create_folder: 'ساخت پوشه ناموفق بود',
          select_files: 'فایل(ها) را انتخاب کنید',
          no_items_selected: 'موردی انتخاب نشده',
          delete_confirm: 'از حذف این مورد اطمینان دارید؟',
          delete_selected_confirm: 'از حذف %s مورد انتخاب‌شده اطمینان دارید؟',
          rename_prompt: 'نام جدید را وارد کنید',
          rename_failed: 'تغییر نام ناموفق بود',
          delete_failed: 'حذف ناموفق بود',
          upload_failed: 'آپلود %s ناموفق بود',
          invalid_credentials: 'نام کاربری یا رمز عبور اشتباه است',
          login_failed: 'ورود ناموفق بود',
          quota_title: 'فضای آپلود (سهمیه)',
          quota_help: 'فضایی که این کاربر می‌تواند روی مموری متصل برای آپلود استفاده کند (حداقل ۱۰۰ مگابایت، حداکثر ظرفیت مموری). خالی = بدون اجازه آپلود. با اتصال مموری دیگر، همه سهمیه‌ها حذف می‌شوند و باید دوباره تعیین شوند.',
          quota_memory: 'مموری',
          quota_free: 'آزاد',
          quota_allocated: 'اختصاص‌یافته',
          quota_assignable: 'قابل اختصاص',
          quota_used: 'مصرف‌شده',
          quota_no_memory: 'مموری متصل نیست: برای تعیین فضا مموری را وصل کنید.',
          quota_none_msg: 'هنوز فضای آپلودی تعیین نشده است.',
          quota_min: 'حداقل سهمیه ۱۰۰ مگابایت است',
          quota_not_assigned: 'بدون فضای آپلود',
          quota_clear: 'بدون فضای آپلود',
          quota_your_space: 'فضای آپلود شما',
          quota_blocked_msg: 'آپلود ممکن نیست: برای این مموری فضایی به حساب شما اختصاص داده نشده. به ادمین اطلاع دهید.',
          quota_exceeds_msg: 'فضای آپلود کافی نیست',
          save_failed: 'ذخیره ناموفق بود',
          admin_saved: 'اطلاعات ادمین ذخیره شد',
          hotspot_saved: 'تنظیمات هات‌اسپات ذخیره شد',
          update_success: 'به‌روزرسانی موفق - در حال راه‌اندازی مجدد',
          update_failed: 'به‌روزرسانی ناموفق: %s',
          update_uptodate: 'نرم‌افزار به‌روز است',
          req_failed: 'درخواست ناموفق بود',
          password_length: 'رمز عبور باید حداقل ۸ کاراکتر باشد',
          ssid_required: 'SSID الزامی است',
          username_required: 'نام کاربری نمی‌تواند خالی باشد',
          password_required: 'رمز عبور نمی‌تواند خالی باشد',
          logout: 'خروج',
          file_exists_title: 'فایل از قبل وجود دارد',
          file_exists_msg: 'فایلی با نام "%s" از قبل در این پوشه وجود دارد. می‌خواهید چه کاری انجام دهید؟',
          replace: 'جایگزینی',
          keep_both: 'نگه‌داشتن هر دو',
          // new network strings
          network_mode: 'حالت شبکه',
          mode: 'حالت',
          hotspot_mode: 'هات‌اسپات دستگاه',
          wifi_mode: 'اتصال به وای‌فای/روتر',
          configure_hotspot: 'تنظیم هات‌اسپات',
          scan_wifi: 'اسکن شبکه‌ها',
          current_ip: 'آدرس فعلی:',
          network_status: 'وضعیت',
          connected: 'متصل',
          disconnected: 'قطع',
          fallback_hotspot: 'هات‌اسپات (پشتیبان)',
          wifi_scan_failed: 'اسکن ناموفق',
          wifi_saved: 'تنظیمات وای‌فای ذخیره شد',
          network_mode_saved: 'حالت شبکه ذخیره شد',
          applying_network: 'در حال اعمال تنظیمات شبکه...',
          wifi_connect_failed: 'اتصال وای‌فای ناموفق، بازگشت به هات‌اسپات',
          no_wifi_ssid: 'SSID وای‌فای الزامی است',
          access: 'دسترسی',
          network: 'شبکه',
          save_network: 'ذخیره و اعمال شبکه',
          // new client strings
          client_login: 'ورود کلاینت',
          manage_clients: 'مدیریت کلاینت‌ها (کاربران)',
          add_client: 'افزودن کلاینت',
          no_clients: 'هنوز کلاینتی ساخته نشده است.',
          permissions: 'دسترسی‌ها',
          tasks: 'تسک‌ها',
          no_tasks: 'تسکی وجود ندارد',
          tab_files: 'فایل‌ها',
          task_manager: 'تسک منیجر',
          tm_subtitle: 'پروژه تعریف کنید، تسک‌ها را به کلاینت‌ها بدهید و پیشرفت کار را دنبال کنید',
          tm_refresh: '⟳ بروزرسانی',
          tm_new_project: '+ پروژه جدید',
          tm_new_project_title: 'پروژه جدید',
          tm_edit_project: 'ویرایش پروژه',
          tm_overview: 'نمای کلی',
          tm_projects: 'پروژه‌ها',
          tm_clients: 'کلاینت‌ها',
          tm_my_subtitle: 'تسک‌هایی که به شما داده شده است. با پیشرفت کار وضعیت آن‌ها را بروز کنید.',
          tm_project_name: 'نام پروژه',
          tm_description: 'توضیحات (اختیاری)',
          tm_due_date: 'موعد انجام',
          tm_status: 'وضعیت',
          tm_color: 'رنگ',
          tm_task_title: 'عنوان تسک',
          tm_priority: 'اولویت',
          tm_assign_to: 'اختصاص به',
          tm_assign_hint: 'یک یا چند کلاینت انتخاب کنید. برای هر کلاینت یک تسک جداگانه ساخته می‌شود تا هرکس انجام آن را مستقل ثبت کند.',
          tm_unassigned: 'بدون مسئول',
          tm_deleted_client: '(کلاینت حذف‌شده)',
          tm_no_clients_hint: 'هنوز کلاینتی وجود ندارد. ابتدا از تنظیمات ← کلاینت‌ها، کلاینت بسازید.',
          tm_new_task: 'تسک جدید',
          tm_edit_task: 'ویرایش تسک',
          tm_add_task: '+ افزودن تسک',
          tm_edit: 'ویرایش',
          tm_all: 'همه',
          tm_all_clients: 'همه کلاینت‌ها',
          tm_search: 'جستجوی تسک...',
          tm_search_projects: 'جستجوی پروژه...',
          tm_list: 'لیست',
          tm_board: 'بُرد',
          tm_toggle_done: 'تغییر وضعیت انجام‌شده',
          tm_back_projects: '← پروژه‌ها',
          st_todo: 'انجام نشده',
          st_in_progress: 'در حال انجام',
          st_done: 'انجام شد',
          pr_low: 'کم',
          pr_medium: 'متوسط',
          pr_high: 'زیاد',
          pr_urgent: 'فوری',
          ps_active: 'فعال',
          ps_on_hold: 'متوقف',
          ps_archived: 'بایگانی',
          ps_completed: 'تکمیل‌شده',
          pf_all: 'همه پروژه‌ها',
          pf_active: 'فعال',
          pf_completed: 'تکمیل‌شده',
          pf_on_hold: 'متوقف',
          pf_archived: 'بایگانی',
          tm_overdue: 'عقب‌افتاده',
          tm_progress: 'پیشرفت کلی',
          tm_total_tasks: 'تسک‌ها',
          tm_project_progress: 'پیشرفت پروژه‌ها',
          tm_client_workload: 'پیشرفت کلاینت‌ها',
          tm_no_assigned: 'هنوز تسکی اختصاص داده نشده است.',
          tm_needs_attention: 'نیازمند توجه',
          tm_nothing_overdue: 'هیچ تسک عقب‌افتاده‌ای وجود ندارد 🎉',
          tm_recent_activity: 'فعالیت‌های اخیر',
          tm_no_events: 'هنوز فعالیتی ثبت نشده. گزارش کار کلاینت‌ها اینجا نمایش داده می‌شود.',
          tm_no_projects: 'هنوز پروژه‌ای ندارید. برای شروع اولین پروژه را بسازید.',
          tm_no_tasks_in_project: 'این پروژه هنوز تسکی ندارد.',
          tm_no_match: 'موردی با این فیلترها پیدا نشد.',
          tm_open_tasks: 'باز',
          tm_by_admin: 'مدیر',
          tm_new: 'جدید',
          tm_done_of: '{d} از {t} انجام شد',
          tm_ev_done: '{u} تسک {t} را در پروژه {p} انجام داد',
          tm_ev_started: '{u} کار روی {t} را در پروژه {p} شروع کرد',
          tm_ev_reopened: '{u} تسک {t} را در پروژه {p} دوباره باز کرد',
          tm_ev_noted: '{u} برای تسک {t} در پروژه {p} یادداشت گذاشت',
          tm_just_now: 'همین الان',
          tm_min_ago: '{n} دقیقه پیش',
          tm_hour_ago: '{n} ساعت پیش',
          tm_day_ago: '{n} روز پیش',
          tm_name_required: 'نام پروژه الزامی است',
          tm_title_required: 'عنوان تسک الزامی است',
          tm_saved: 'ذخیره شد ✓',
          tm_save_failed: 'ذخیره ناموفق بود',
          tm_delete_project_confirm: 'این پروژه و همه تسک‌هایش حذف شود؟',
          tm_delete_task_confirm: 'این تسک حذف شود؟',
          tm_start: 'شروع',
          tm_mark_done: 'انجام شد',
          tm_reopen: 'بازگشایی',
          tm_add_note: 'یادداشتی برای مدیر بنویسید...',
          tm_note_saved: 'یادداشت ذخیره شد ✓',
          tm_my_progress: 'پیشرفت من',
          tm_no_my_tasks: 'هنوز تسکی به شما اختصاص داده نشده است.',
          tm_nice_job: 'آفرین! تسک انجام شد ✓',
          logged_in_as: 'کاربر وارد شده',
          // رشته‌های محدودسازی کلاینت به یک یا چند پوشه مشخص
          restricted_folder: 'پوشه‌های مجاز',
          restricted_folder_help: 'در صورت تنظیم، این کلاینت فقط می‌تواند داخل این پوشه‌ها (و زیرپوشه‌هایشان) را ببیند/آپلود/دانلود کند. برای محدودسازی به یک پوشه، یک پوشه اضافه کنید؛ یا چند پوشه اضافه کنید تا دسترسی این کلاینت دقیقاً به همان پوشه‌ها محدود شود.',
          restricted_folder_none: 'دسترسی کامل به USB (بدون محدودیت)',
          add_folder: '+ افزودن پوشه…',
          browse: 'انتخاب پوشه…',
          clear: 'حذف همه محدودیت‌ها',
          choose_folder: 'انتخاب پوشه',
          up_one_level: '⬆ بالا',
          select_this_folder: 'افزودن همین پوشه',
          guest_tab: 'مهمان',
          guest_title: 'دسترسی مهمان (بدون ورود)',
          guest_help: 'در صورت فعال بودن، یک تب «فایل‌های مهمان» در صفحه ورود نمایش داده می‌شود. هر کسی می‌تواند بدون نام کاربری و رمز عبور در پوشه‌ای که انتخاب می‌کنید آپلود/دانلود کند و هیچ چیزی خارج از آن پوشه را نمی‌بیند.',
          guest_enable: 'فعال‌سازی دسترسی مهمان',
          guest_folder: 'پوشه مهمان',
          guest_no_folder: 'پوشه‌ای انتخاب نشده',
          guest_clear: 'پاک کردن',
          guest_allow_upload: 'مهمان می‌تواند آپلود کند',
          guest_allow_download: 'مهمان می‌تواند دانلود کند',
          guest_save: 'ذخیره تنظیمات مهمان',
          guest_saved: 'تنظیمات مهمان ذخیره شد.',
          guest_pick_subfolder: 'ابتدا وارد یک پوشه شوید (ریشه درایو نمی‌تواند پوشه مهمان باشد).',
          guest_use_folder: 'استفاده از همین پوشه'
      }
  };

  let currentLang = localStorage.getItem('ui-lang') || 'en';
  if (!TRANSLATIONS[currentLang]) currentLang = 'en';

  // ==================== DARK MODE ====================
  // Persisted the same way as the language preference, so it's remembered
  // per-browser and (being the same origin) also applies automatically to
  // the Connected Clients page when it's opened in a new tab.
  let currentTheme = localStorage.getItem('ui-theme') || 'dark';

  function applyTheme(theme){
      currentTheme = (theme === 'dark') ? 'dark' : 'light';
      localStorage.setItem('ui-theme', currentTheme);
      document.documentElement.setAttribute('data-theme', currentTheme);
      const btn = document.getElementById('themeToggle');
      if (btn) btn.textContent = currentTheme === 'dark' ? '☀️' : '🌙';
  }

  function toggleTheme(){
      applyTheme(currentTheme === 'dark' ? 'light' : 'dark');
  }

  // ==================== QUICK GUIDE (collapsible) ====================
  // Collapsed by default so the right-hand column stays compact; remembered
  // per-browser like theme/language so it doesn't re-open on every reload
  // once the user has picked a state.
  let quickGuideCollapsed = localStorage.getItem('quick-guide-collapsed');
  quickGuideCollapsed = (quickGuideCollapsed === null) ? true : (quickGuideCollapsed === 'true');

  function applyQuickGuideState(){
      const body = document.getElementById('guideText');
      const icon = document.getElementById('guideToggleIcon');
      if (!body || !icon) return;
      body.classList.toggle('guide-collapsed', quickGuideCollapsed);
      icon.classList.toggle('guide-icon-collapsed', quickGuideCollapsed);
  }

  function toggleQuickGuide(){
      quickGuideCollapsed = !quickGuideCollapsed;
      localStorage.setItem('quick-guide-collapsed', String(quickGuideCollapsed));
      applyQuickGuideState();
  }

  function t(key) {
      const lang = TRANSLATIONS[currentLang] || TRANSLATIONS['en'];
      return lang[key] || key;
  }

  function applyLanguage(lang) {
      currentLang = lang;
      localStorage.setItem('ui-lang', lang);
      // update elements with data-i18n
      document.querySelectorAll('[data-i18n]').forEach(el => {
          const key = el.getAttribute('data-i18n');
          if (el.placeholder !== undefined) {
              el.placeholder = t(key);
          } else if (el.tagName === 'INPUT' && (el.type === 'text' || el.type === 'password')) {
              el.placeholder = t(key);
          } else {
              el.innerText = t(key);
          }
      });
      // specific element for selected_count label
      const selLabel = document.querySelector('#multiSelectBar span[data-i18n="selected_count"]');
      if (selLabel) selLabel.innerText = t('selected_count');
      // guide text
      document.getElementById('guideText').innerHTML = t('guide_text');
      document.getElementById('langToggle').textContent = currentLang === 'fa' ? 'EN' : 'FA';
      // re-render file list with new translations
      if (typeof loadList === 'function') loadList(currentPath);
      if (typeof tmOnLangChange === 'function') tmOnLangChange();
  }

  // ==================== TASK MANAGER (admin) + MY TASKS (client) ====================
  // Admin: a full Task Manager tab - define projects, add tasks to each project,
  // assign them to clients, and see live progress / who finished what.
  // Client: a "My Tasks" tab showing ONLY their own tasks, grouped by project;
  // they can start / finish / reopen a task and leave a note for the admin.
  function escapeTaskHtml(str){
    const div = document.createElement('div');
    div.textContent = str == null ? '' : String(str);
    return div.innerHTML;
  }

  const TM_COLORS = ['#2563eb','#10b981','#f59e0b','#ef4444','#8b5cf6','#ec4899','#14b8a6','#64748b'];
  const TM_PRIORITIES = ['low','medium','high','urgent'];
  const TM_STATUSES = ['todo','in_progress','done'];
  const TM_PROJECT_STATUSES = ['active','on_hold','archived'];
  const TM_PRIO_COLOR = { low:'#94a3b8', medium:'#2563eb', high:'#f59e0b', urgent:'#ef4444' };
  const TM_PRIO_CLASS = { low:'', medium:'blue', high:'amber', urgent:'red' };
  const TM_STATUS_CLASS = { todo:'', in_progress:'amber', done:'green' };
  const TM_STATUS_KEY = { todo:'st_todo', in_progress:'st_in_progress', done:'st_done' };

  const TM = {
    inited:false, loaded:false, active:false, view:'files',
    projects:[], events:[], clients:[],
    sub:'overview', pid:null,
    pq:'', pfilter:'all',
    tq:'', tstatus:'all', tassignee:'all', layout:'list',
    openClients:{}, lastSeen:0, prevSeen:0,
    editProject:null, editTask:null, projColor:TM_COLORS[0]
  };
  const MY = { tasks:[], filter:'all', loaded:false, isClient:false };

  // ---------- helpers ----------
  function tmEsc(s){
    return String(s == null ? '' : s).replace(/[&<>"']/g, function(c){
      return ({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;',"'":'&#39;'})[c];
    });
  }
  function tmFmt(key, vars){
    let s = t(key);
    for (const k in vars) s = s.split('{' + k + '}').join(vars[k]);
    return s;
  }
  function tmColor(c){ return /^#[0-9a-fA-F]{6}$/.test(c || '') ? c : '#2563eb'; }
  function tmToday(){
    const d = new Date();
    return d.getFullYear() + '-' + String(d.getMonth()+1).padStart(2,'0') + '-' + String(d.getDate()).padStart(2,'0');
  }
  function tmIsOverdue(k){ return k.status !== 'done' && !!k.due && k.due < tmToday(); }
  function tmFmtDate(s){
    if (!s) return '';
    const p = s.split('-');
    if (p.length !== 3) return s;
    const d = new Date(+p[0], +p[1]-1, +p[2]);
    try {
      if (currentLang === 'fa') return d.toLocaleDateString('fa-IR-u-ca-persian', {year:'numeric', month:'short', day:'numeric'});
      return d.toLocaleDateString('en-GB', {year:'numeric', month:'short', day:'numeric'});
    } catch(e){ return s; }
  }
  function tmTimeAgo(ts){
    if (!ts) return '';
    const diff = Math.max(0, Date.now()/1000 - ts);
    if (diff < 60) return t('tm_just_now');
    if (diff < 3600) return tmFmt('tm_min_ago', {n: Math.floor(diff/60)});
    if (diff < 86400) return tmFmt('tm_hour_ago', {n: Math.floor(diff/3600)});
    if (diff < 86400*7) return tmFmt('tm_day_ago', {n: Math.floor(diff/86400)});
    try {
      const d = new Date(ts*1000);
      return currentLang === 'fa'
        ? d.toLocaleDateString('fa-IR-u-ca-persian', {year:'numeric', month:'short', day:'numeric'})
        : d.toLocaleDateString('en-GB', {year:'numeric', month:'short', day:'numeric'});
    } catch(e){ return ''; }
  }
  function tmFmtDateTime(ts){
    if (ts == null || ts === '') return '';
    let d;
    if (typeof ts === 'number' || /^\d+(\.\d+)?$/.test(String(ts))) {
      const n = Number(ts);
      d = new Date(n < 1e12 ? n * 1000 : n);   // seconds (server) or ms
    } else {
      d = new Date(ts);
    }
    if (isNaN(d.getTime())) return String(ts);
    try {
      return currentLang === 'fa'
        ? d.toLocaleString('fa-IR-u-ca-persian', {year:'numeric', month:'short', day:'numeric', hour:'2-digit', minute:'2-digit'})
        : d.toLocaleString('en-GB', {year:'numeric', month:'short', day:'numeric', hour:'2-digit', minute:'2-digit'});
    } catch(e){ return d.toLocaleString(); }
  }
  function tmCounts(tasks){
    const c = {total:tasks.length, done:0, prog:0, todo:0, overdue:0, pct:0};
    tasks.forEach(k => {
      if (k.status === 'done') c.done++;
      else if (k.status === 'in_progress') c.prog++;
      else c.todo++;
      if (tmIsOverdue(k)) c.overdue++;
    });
    c.pct = c.total ? Math.round(c.done * 100 / c.total) : 0;
    return c;
  }
  function tmBar(c, lg){
    const d = c.total ? c.done * 100 / c.total : 0;
    const p = c.total ? c.prog * 100 / c.total : 0;
    return `<div class="tm-bar${lg ? ' lg' : ''}"><span class="seg done" style="width:${d}%"></span><span class="seg prog" style="width:${p}%"></span></div>`;
  }
  function tmClientName(id){
    if (!id) return t('tm_unassigned');
    const c = TM.clients.find(x => x.id === id);
    return c ? c.username : t('tm_deleted_client');
  }
  function tmAvatar(name){
    const n = name || '?';
    let h = 0;
    for (const ch of n) h = (h * 31 + ch.charCodeAt(0)) % 360;
    return `<span class="tm-av" style="background:hsl(${h},58%,46%)" title="${tmEsc(n)}">${tmEsc((n.trim().charAt(0) || '?').toUpperCase())}</span>`;
  }
  function tmProjectCompleted(p){ return p.tasks.length > 0 && p.tasks.every(k => k.status === 'done'); }
  function tmProjectChip(p){
    if (p.status === 'archived') return `<span class="tm-chip">🗄 ${t('ps_archived')}</span>`;
    if (p.status === 'on_hold') return `<span class="tm-chip amber">⏸ ${t('ps_on_hold')}</span>`;
    if (tmProjectCompleted(p)) return `<span class="tm-chip green">✓ ${t('ps_completed')}</span>`;
    return `<span class="tm-chip blue">● ${t('ps_active')}</span>`;
  }
  function tmPrioChip(k){ return `<span class="tm-chip ${TM_PRIO_CLASS[k.priority] || ''}">⚑ ${t('pr_' + k.priority)}</span>`; }
  function tmStatusChip(k){ return `<span class="tm-chip ${TM_STATUS_CLASS[k.status] || ''}">${t(TM_STATUS_KEY[k.status] || 'st_todo')}</span>`; }
  function tmDueChip(k){
    if (!k.due) return '';
    const od = tmIsOverdue(k);
    return `<span class="tm-chip ${od ? 'red' : ''}">${od ? '⚠ ' + t('tm_overdue') + ' · ' : '📅 '}${tmEsc(tmFmtDate(k.due))}</span>`;
  }
  function tmEmpty(icon, text, withBtn){
    return `<div class="tm-empty"><div class="ic">${icon}</div><div>${tmEsc(text)}</div>` +
      (withBtn ? `<div style="margin-top:14px"><button class="btn btn-primary" data-act="new-project">${t('tm_new_project')}</button></div>` : '') + `</div>`;
  }
  let _tmToastTimer = null;
  function tmToast(msg){
    const el = document.getElementById('tmToast');
    if (!el) return;
    el.textContent = msg;
    el.classList.add('show');
    clearTimeout(_tmToastTimer);
    _tmToastTimer = setTimeout(() => el.classList.remove('show'), 2200);
  }
  async function tmApi(url, method, body){
    try {
      const r = await fetch(url, {
        method: method,
        headers: {'Content-Type': 'application/json'},
        body: body ? JSON.stringify(body) : undefined
      });
      const j = await r.json().catch(() => ({}));
      if (!r.ok || !j.ok) { alert(j.msg || t('tm_save_failed')); return null; }
      return j;
    } catch(e){ alert(t('tm_save_failed')); return null; }
  }
  function tmUserBusy(){
    const a = document.activeElement;
    if (a && ['INPUT','TEXTAREA','SELECT'].indexOf(a.tagName) >= 0) {
      const v = document.getElementById('tmView');
      if (v && v.contains(a)) return true;
    }
    return ['tmProjectModal','tmTaskModal'].some(id => document.getElementById(id).style.display === 'flex');
  }

  // ---------- data loading ----------
  function tmMaxEventTs(){ return TM.events.reduce((m, e) => Math.max(m, e.ts || 0), 0); }
  function tmUpdateBadge(){
    const b = document.getElementById('tmTabBadge');
    if (!b) return;
    const n = TM.events.filter(e => !e.by_admin && (e.ts || 0) > TM.lastSeen).length;
    b.textContent = n > 99 ? '99+' : String(n);
    b.style.display = (n > 0 && !TM.active) ? '' : 'none';
  }
  async function tmLoad(force){
    try {
      const r = await fetch('/api/tm/data');
      if (!r.ok) return;
      const j = await r.json();
      if (!j.ok) return;
      TM.projects = j.projects || [];
      TM.events = j.events || [];
      TM.clients = j.clients || [];
      if (!TM.loaded) {
        TM.loaded = true;
        const stored = localStorage.getItem('tm-last-seen');
        if (stored === null) { TM.lastSeen = tmMaxEventTs(); localStorage.setItem('tm-last-seen', String(TM.lastSeen)); }
        else TM.lastSeen = parseFloat(stored) || 0;
        TM.prevSeen = TM.lastSeen;
      }
      if (TM.active && (force || !tmUserBusy())) tmRender();
      tmUpdateBadge();
    } catch(e){}
  }

  // ---------- view switching ----------
  function tmSwitchView(v){
    TM.view = v;
    document.querySelectorAll('.view-tab').forEach(b => b.classList.toggle('active', b.dataset.view === v));
    document.getElementById('filesView').style.display = (v === 'files') ? '' : 'none';
    document.getElementById('tmView').style.display = (v === 'tm') ? '' : 'none';
    document.getElementById('myTasksView').style.display = (v === 'mytasks') ? '' : 'none';
    TM.active = (v === 'tm');
    try { sessionStorage.setItem('ui-view', v); } catch(e){}
    if (v === 'tm') {
      TM.prevSeen = TM.lastSeen || 0;
      if (TM.loaded) tmRender();
      tmLoad(true);
    }
    if (v === 'mytasks') { if (MY.loaded) myRender(); loadMyTasks(); }
    tmUpdateBadge();
  }
  function tmOnLangChange(){
    if (!TM.inited) return;
    if (TM.active && TM.loaded) tmRender();
    if (TM.view === 'mytasks' && MY.loaded) myRender();
  }

  // ---------- admin: rendering ----------
  function tmRender(){
    const body = document.getElementById('tmBody');
    if (!body) return;
    if (TM.pid && !TM.projects.find(p => p.id === TM.pid)) TM.pid = null;
    document.querySelectorAll('#tmSubnav .tm-sub').forEach(b => b.classList.toggle('active', b.dataset.sub === (TM.pid ? 'projects' : TM.sub)));
    if (TM.pid) body.innerHTML = tmDetailHtml();
    else if (TM.sub === 'projects') body.innerHTML = tmProjectsHtml();
    else if (TM.sub === 'clients') body.innerHTML = tmClientsHtml();
    else body.innerHTML = tmOverviewHtml();
    // everything currently on screen counts as "seen"
    const mx = tmMaxEventTs();
    if (mx > TM.lastSeen) { TM.lastSeen = mx; localStorage.setItem('tm-last-seen', String(mx)); }
    tmUpdateBadge();
  }

  function tmEventHtml(e){
    const who = e.by_admin ? t('tm_by_admin') : (e.by || '?');
    let key, icon;
    if (e.type === 'note') { key = 'tm_ev_noted'; icon = '📝'; }
    else if (e.status === 'in_progress') { key = 'tm_ev_started'; icon = '▶️'; }
    else if (e.status === 'todo') { key = 'tm_ev_reopened'; icon = '↩️'; }
    else { key = 'tm_ev_done'; icon = '✅'; }
    const text = tmFmt(key, {
      u: '<b>' + tmEsc(who) + '</b>',
      t: '<b dir="auto">' + tmEsc(e.task_title) + '</b>',
      p: '<b dir="auto">' + tmEsc(e.project_name) + '</b>'
    });
    const isNew = !e.by_admin && (e.ts || 0) > TM.prevSeen;
    const noteLine = (e.type === 'note' && e.note) ? `<div class="small" dir="auto" style="margin-top:2px">“${tmEsc(e.note)}”</div>` : '';
    return `<div class="tm-feed-item"><div class="ic">${icon}</div><div style="min-width:0"><div>${text}${isNew ? `<span class="tm-new">${t('tm_new')}</span>` : ''}</div>${noteLine}<div class="when">${tmEsc(new Date(e.ts*1000).toLocaleString())}</div></div></div>`;
  }

  function tmProjectRow(p){
    const c = tmCounts(p.tasks);
    return `<div class="tm-prow" data-act="open-project" data-pid="${tmEsc(p.id)}">
      <div class="tm-prow-top"><span class="tm-dot" style="background:${tmColor(p.color)}"></span><strong dir="auto">${tmEsc(p.name)}</strong><span class="tm-pct">${c.pct}%</span></div>
      ${tmBar(c)}
      <div class="small">${tmFmt('tm_done_of', {d:c.done, t:c.total})}${c.overdue ? ` · <span style="color:var(--tm-red)">${c.overdue} ${t('tm_overdue')}</span>` : ''}</div>
    </div>`;
  }

  function tmOverviewHtml(){
    if (!TM.projects.length) return tmEmpty('📋', t('tm_no_projects'), true);
    const live = TM.projects.filter(p => p.status !== 'archived');
    const all = [].concat.apply([], live.map(p => p.tasks));
    const c = tmCounts(all);
    const hero = `<div class="tm-hero">
        <div class="tm-ring" style="--p:${c.pct}"><span>${c.pct}%</span></div>
        <div style="flex:1; min-width:220px">
          <div style="font-weight:700; font-size:18px; color:var(--muted)">${t('tm_progress')}</div>
          <div class="small">${tmFmt('tm_done_of', {d:c.done, t:c.total})}</div>
          ${tmBar(c, true)}
        </div>
      </div>
      <div class="tm-stats">
        <div class="tm-stat"><div class="n">${live.length}</div><div class="l">${t('tm_projects')}</div></div>
        <div class="tm-stat"><div class="n">${c.total}</div><div class="l">${t('tm_total_tasks')}</div></div>
        <div class="tm-stat green"><div class="n">${c.done}</div><div class="l">${t('st_done')}</div></div>
        <div class="tm-stat amber"><div class="n">${c.prog}</div><div class="l">${t('st_in_progress')}</div></div>
        <div class="tm-stat blue"><div class="n">${c.todo}</div><div class="l">${t('st_todo')}</div></div>
        <div class="tm-stat red"><div class="n">${c.overdue}</div><div class="l">${t('tm_overdue')}</div></div>
      </div>`;

    const sortedProjects = live.slice().sort((a, b) => tmCounts(a.tasks).pct - tmCounts(b.tasks).pct);
    const projPanel = `<div class="tm-panel"><h4>${t('tm_project_progress')}</h4>${
      sortedProjects.length ? sortedProjects.map(tmProjectRow).join('') : `<div class="small">${t('tm_no_projects')}</div>`}</div>`;

    // client workload
    const byClient = {};
    all.forEach(k => { const key = k.assignee_id || ''; (byClient[key] = byClient[key] || []).push(k); });
    const rows = Object.keys(byClient).map(key => {
      const cc = tmCounts(byClient[key]);
      const nm = tmClientName(key || null);
      return `<div class="tm-prow" data-act="goto-client" data-cid="${tmEsc(key)}">
        <div class="tm-prow-top">${tmAvatar(nm)}<strong dir="auto">${tmEsc(nm)}</strong><span class="tm-pct">${cc.pct}%</span></div>
        ${tmBar(cc)}
        <div class="small">${tmFmt('tm_done_of', {d:cc.done, t:cc.total})}${cc.overdue ? ` · <span style="color:var(--tm-red)">${cc.overdue} ${t('tm_overdue')}</span>` : ''}</div>
      </div>`;
    });
    const workPanel = `<div class="tm-panel"><h4>${t('tm_client_workload')}</h4>${rows.length ? rows.join('') : `<div class="small">${t('tm_no_assigned')}</div>`}</div>`;

    // needs attention (overdue)
    const overdue = [];
    live.forEach(p => p.tasks.forEach(k => { if (tmIsOverdue(k)) overdue.push({p:p, k:k}); }));
    overdue.sort((a, b) => a.k.due < b.k.due ? -1 : 1);
    const attPanel = `<div class="tm-panel"><h4>⚠ ${t('tm_needs_attention')}</h4>${
      overdue.length ? overdue.slice(0, 6).map(o => `<div class="tm-att" data-act="open-project" data-pid="${tmEsc(o.p.id)}">
          ${tmAvatar(tmClientName(o.k.assignee_id))}
          <div style="min-width:0; flex:1"><div dir="auto" style="font-weight:600">${tmEsc(o.k.title)}</div><div class="small" dir="auto">${tmEsc(o.p.name)}</div></div>
          <span class="tm-chip red">${tmEsc(tmFmtDate(o.k.due))}</span></div>`).join('')
        : `<div class="small">${t('tm_nothing_overdue')}</div>`}</div>`;

    const feedPanel = `<div class="tm-panel"><h4>🕑 ${t('tm_recent_activity')}</h4>${
      TM.events.length ? TM.events.slice(0, 10).map(tmEventHtml).join('') : `<div class="small">${t('tm_no_events')}</div>`}</div>`;

    return hero + `<div class="tm-cols"><div>${projPanel}${workPanel}</div><div>${attPanel}${feedPanel}</div></div>`;
  }

  // ----- Projects tab -----
  function tmProjectsHtml(){
    const opts = ['all','active','completed','on_hold','archived'].map(v =>
      `<option value="${v}" ${TM.pfilter === v ? 'selected' : ''}>${t('pf_' + v)}</option>`).join('');
    return `<div class="tm-toolbar">
        <input class="tm-input" id="tmPSearch" type="text" placeholder="${tmEsc(t('tm_search_projects'))}" value="${tmEsc(TM.pq)}">
        <select class="tm-select" id="tmPFilter">${opts}</select>
      </div><div id="tmProjGrid">${tmProjectCardsHtml()}</div>`;
  }
  function tmProjectCardsHtml(){
    const q = TM.pq.trim().toLowerCase();
    const list = TM.projects.filter(p => {
      const done = tmProjectCompleted(p);
      if (TM.pfilter === 'all' && p.status === 'archived') return false;
      if (TM.pfilter === 'active' && !(p.status === 'active' && !done)) return false;
      if (TM.pfilter === 'completed' && !(done && p.status !== 'archived')) return false;
      if (TM.pfilter === 'on_hold' && p.status !== 'on_hold') return false;
      if (TM.pfilter === 'archived' && p.status !== 'archived') return false;
      if (q && !((p.name || '') + ' ' + (p.description || '')).toLowerCase().includes(q)) return false;
      return true;
    });
    if (!TM.projects.length) return tmEmpty('📋', t('tm_no_projects'), true);
    if (!list.length) return tmEmpty('🔎', t('tm_no_match'));
    list.sort((a, b) => (b.updated || 0) - (a.updated || 0));
    return `<div class="tm-grid">${list.map(p => {
      const c = tmCounts(p.tasks);
      const uniq = [];
      p.tasks.forEach(k => { if (k.assignee_id && uniq.indexOf(k.assignee_id) < 0) uniq.push(k.assignee_id); });
      const avs = uniq.slice(0, 4).map(id => tmAvatar(tmClientName(id))).join('') + (uniq.length > 4 ? `<span class="tm-av" style="background:#64748b">+${uniq.length - 4}</span>` : '');
      return `<div class="tm-pcard" style="--pc:${tmColor(p.color)}" data-act="open-project" data-pid="${tmEsc(p.id)}">
        <div style="display:flex; justify-content:space-between; gap:10px; align-items:flex-start">
          <div style="min-width:0"><div class="tm-ptitle" dir="auto">${tmEsc(p.name)}</div><div style="margin-top:4px">${tmProjectChip(p)}</div></div>
          <div class="tm-pct-big">${c.pct}%</div>
        </div>
        <div class="tm-pdesc" dir="auto">${tmEsc(p.description || '')}</div>
        ${tmBar(c)}
        <div class="small">${tmFmt('tm_done_of', {d:c.done, t:c.total})}${c.overdue ? ` · <span style="color:var(--tm-red)">${c.overdue} ${t('tm_overdue')}</span>` : ''}</div>
        <div class="tm-pfoot">
          <div style="display:flex; align-items:center; gap:8px">
            <span class="tm-avs">${avs}</span>
            ${p.due ? `<span class="small">📅 ${tmEsc(tmFmtDate(p.due))}</span>` : ''}
          </div>
          <div class="tm-pactions">
            <button class="tm-ib" data-act="edit-project" data-pid="${tmEsc(p.id)}" title="${tmEsc(t('tm_edit'))}">✎</button>
            <button class="tm-ib danger" data-act="delete-project" data-pid="${tmEsc(p.id)}" title="${tmEsc(t('delete'))}">🗑</button>
          </div>
        </div>
      </div>`;
    }).join('')}</div>`;
  }

  // ----- Clients tab -----
  function tmClientsHtml(){
    const groups = {};
    TM.clients.forEach(c => { groups[c.id] = []; });
    TM.projects.forEach(p => {
      if (p.status === 'archived') return;
      p.tasks.forEach(k => {
        const key = k.assignee_id || '';
        (groups[key] = groups[key] || []).push({p:p, k:k});
      });
    });
    const keys = Object.keys(groups).filter(key => key !== '' || groups[key].length);
    if (!keys.length) return tmEmpty('👤', t('tm_no_clients_hint'));
    return keys.map(key => {
      const items = groups[key];
      const c = tmCounts(items.map(i => i.k));
      const nm = tmClientName(key || null);
      const open = !!TM.openClients[key];
      let rows = '';
      if (open) {
        rows = `<div class="tm-cbody">${items.length ? items.slice().sort((a, b) => (a.k.status === 'done') - (b.k.status === 'done')).map(i => `
          <div class="tm-crow" data-act="open-project" data-pid="${tmEsc(i.p.id)}">
            <span class="tm-dot" style="background:${tmColor(i.p.color)}"></span>
            <span dir="auto" style="flex:1; min-width:140px; ${i.k.status === 'done' ? 'text-decoration:line-through; color:var(--muted-2);' : 'font-weight:600;'}">${tmEsc(i.k.title)}</span>
            <span class="small" dir="auto">${tmEsc(i.p.name)}</span>
            ${tmDueChip(i.k)} ${tmStatusChip(i.k)}
          </div>`).join('') : `<div class="small" style="padding:10px 0">${t('tm_no_assigned')}</div>`}</div>`;
      }
      return `<div class="tm-ccard">
        <div class="tm-chead" data-act="toggle-client" data-cid="${tmEsc(key)}">
          ${tmAvatar(nm)}
          <div style="min-width:130px"><div style="font-weight:700; color:var(--muted)" dir="auto">${tmEsc(nm)}</div>
            <div class="small">${c.total - c.done} ${t('tm_open_tasks')} · ${c.done} ${t('st_done')}${c.overdue ? ` · <span style="color:var(--tm-red)">${c.overdue} ${t('tm_overdue')}</span>` : ''}</div></div>
          <div style="flex:1; min-width:140px">${tmBar(c)}</div>
          <span class="tm-pct">${c.pct}%</span>
          <span style="color:var(--muted-2)">${open ? '▴' : '▾'}</span>
        </div>${rows}
      </div>`;
    }).join('');
  }

  // ----- Project detail -----
  function tmDetailHtml(){
    const p = TM.projects.find(x => x.id === TM.pid);
    const c = tmCounts(p.tasks);
    const statusOpts = [['all','tm_all'],['todo','st_todo'],['in_progress','st_in_progress'],['done','st_done'],['overdue','tm_overdue']]
      .map(o => `<option value="${o[0]}" ${TM.tstatus === o[0] ? 'selected' : ''}>${t(o[1])}</option>`).join('');
    const asg = [`<option value="all">${t('tm_all_clients')}</option>`, `<option value="none" ${TM.tassignee === 'none' ? 'selected' : ''}>${t('tm_unassigned')}</option>`]
      .concat(TM.clients.map(cl => `<option value="${tmEsc(cl.id)}" ${TM.tassignee === cl.id ? 'selected' : ''}>${tmEsc(cl.username)}</option>`)).join('');
    return `<div class="tm-dhead" style="--pc:${tmColor(p.color)}">
        <div style="display:flex; justify-content:space-between; gap:14px; flex-wrap:wrap; align-items:flex-start">
          <div style="min-width:0; flex:1">
            <button class="btn ghost" data-act="back" style="padding:5px 12px; margin-bottom:10px">${t('tm_back_projects')}</button>
            <div style="font-size:22px; font-weight:800; color:var(--muted)" dir="auto">${tmEsc(p.name)}</div>
            <div style="margin:6px 0">${tmProjectChip(p)} ${p.due ? `<span class="tm-chip">📅 ${tmEsc(tmFmtDate(p.due))}</span>` : ''}</div>
            ${p.description ? `<div class="small" dir="auto" style="max-width:640px">${tmEsc(p.description)}</div>` : ''}
          </div>
          <div style="text-align:center; min-width:90px">
            <div class="tm-pct-big" style="font-size:38px; --pc:${tmColor(p.color)}">${c.pct}%</div>
            <div class="small">${tmFmt('tm_done_of', {d:c.done, t:c.total})}</div>
          </div>
        </div>
        ${tmBar(c, true)}
        <div class="tm-meta">
          <span class="tm-chip green">✓ ${c.done} ${t('st_done')}</span>
          <span class="tm-chip amber">▶ ${c.prog} ${t('st_in_progress')}</span>
          <span class="tm-chip">○ ${c.todo} ${t('st_todo')}</span>
          ${c.overdue ? `<span class="tm-chip red">⚠ ${c.overdue} ${t('tm_overdue')}</span>` : ''}
        </div>
        <div style="display:flex; gap:8px; flex-wrap:wrap; margin-top:14px">
          <button class="btn btn-primary" data-act="new-task" data-pid="${tmEsc(p.id)}">${t('tm_add_task')}</button>
          <button class="btn" data-act="edit-project" data-pid="${tmEsc(p.id)}">✎ ${t('tm_edit')}</button>
          <button class="btn" data-act="delete-project" data-pid="${tmEsc(p.id)}" style="color:var(--tm-red); border-color:var(--tm-red)">🗑 ${t('delete')}</button>
        </div>
      </div>
      <div class="tm-toolbar">
        <input class="tm-input" id="tmTSearch" type="text" placeholder="${tmEsc(t('tm_search'))}" value="${tmEsc(TM.tq)}">
        <select class="tm-select" id="tmTStatusF">${statusOpts}</select>
        <select class="tm-select" id="tmTAssigneeF">${asg}</select>
        <div class="tm-seg">
          <button data-act="layout" data-l="list" class="${TM.layout === 'list' ? 'on' : ''}">☰ ${t('tm_list')}</button>
          <button data-act="layout" data-l="board" class="${TM.layout === 'board' ? 'on' : ''}">▦ ${t('tm_board')}</button>
        </div>
      </div>
      <div id="tmTaskList">${tmTaskListHtml(p)}</div>`;
  }

  function tmFilteredTasks(p){
    const q = TM.tq.trim().toLowerCase();
    const rank = {urgent:0, high:1, medium:2, low:3};
    return p.tasks.filter(k => {
      if (TM.tstatus === 'overdue') { if (!tmIsOverdue(k)) return false; }
      else if (TM.tstatus !== 'all' && k.status !== TM.tstatus) return false;
      if (TM.tassignee === 'none') { if (k.assignee_id) return false; }
      else if (TM.tassignee !== 'all' && k.assignee_id !== TM.tassignee) return false;
      if (q && !((k.title || '') + ' ' + (k.description || '') + ' ' + tmClientName(k.assignee_id)).toLowerCase().includes(q)) return false;
      return true;
    }).sort((a, b) => {
      if ((a.status === 'done') !== (b.status === 'done')) return a.status === 'done' ? 1 : -1;
      if (rank[a.priority] !== rank[b.priority]) return rank[a.priority] - rank[b.priority];
      if (a.due !== b.due) return !a.due ? 1 : (!b.due ? -1 : (a.due < b.due ? -1 : 1));
      return (a.created || 0) - (b.created || 0);
    });
  }

  function tmStatusSelect(p, k){
    return `<select class="tm-select mini" data-act="status-select" data-pid="${tmEsc(p.id)}" data-tid="${tmEsc(k.id)}">${
      TM_STATUSES.map(s => `<option value="${s}" ${k.status === s ? 'selected' : ''}>${t(TM_STATUS_KEY[s])}</option>`).join('')}</select>`;
  }

  function tmTaskRowHtml(p, k){
    const nm = tmClientName(k.assignee_id);
    return `<div class="tm-task ${k.status === 'done' ? 'is-done' : ''}" style="--tc:${TM_PRIO_COLOR[k.priority] || '#94a3b8'}">
      <button class="tm-check ${k.status}" data-act="toggle-done" data-pid="${tmEsc(p.id)}" data-tid="${tmEsc(k.id)}" title="${tmEsc(t('tm_toggle_done'))}">${k.status === 'done' ? '✓' : ''}</button>
      <div class="tm-tmain">
        <div class="tm-ttitle" dir="auto">${tmEsc(k.title)}</div>
        ${k.description ? `<div class="small" dir="auto" style="margin-top:2px">${tmEsc(k.description)}</div>` : ''}
        <div class="tm-meta">
          ${tmPrioChip(k)} ${tmStatusChip(k)} ${tmDueChip(k)}
          <span class="tm-chip" style="padding-left:3px">${tmAvatar(nm)} <span dir="auto">${tmEsc(nm)}</span></span>
          ${k.status === 'done' && k.completed_at ? `<span class="tm-chip green">✓ ${tmEsc(k.completed_by || '')} · ${tmEsc(tmFmtDateTime(k.completed_at))}</span>` : ''}
        </div>
        ${k.note ? `<div class="tm-note">📝 <span dir="auto">${tmEsc(k.note)}</span></div>` : ''}
      </div>
      <div class="tm-actions">
        ${tmStatusSelect(p, k)}
        <button class="tm-ib" data-act="edit-task" data-pid="${tmEsc(p.id)}" data-tid="${tmEsc(k.id)}" title="${tmEsc(t('tm_edit'))}">✎</button>
        <button class="tm-ib danger" data-act="delete-task" data-pid="${tmEsc(p.id)}" data-tid="${tmEsc(k.id)}" title="${tmEsc(t('delete'))}">🗑</button>
      </div>
    </div>`;
  }

  function tmTaskListHtml(p){
    if (!p.tasks.length) {
      return tmEmpty('📝', t('tm_no_tasks_in_project')) +
        `<div style="text-align:center"><button class="btn btn-primary" data-act="new-task" data-pid="${tmEsc(p.id)}">${t('tm_add_task')}</button></div>`;
    }
    const list = tmFilteredTasks(p);
    if (!list.length) return tmEmpty('🔎', t('tm_no_match'));
    if (TM.layout === 'board') {
      return `<div class="tm-board">${TM_STATUSES.map((s, idx) => {
        const col = list.filter(k => k.status === s);
        return `<div class="tm-col"><h5><span>${t(TM_STATUS_KEY[s])}</span><span>${col.length}</span></h5>${col.map(k => `
          <div class="tm-bcard" style="--tc:${TM_PRIO_COLOR[k.priority] || '#94a3b8'}">
            <div class="tm-ttitle" dir="auto">${tmEsc(k.title)}</div>
            <div class="tm-meta">${tmPrioChip(k)} ${tmDueChip(k)}</div>
            <div class="tm-meta" style="justify-content:space-between">
              <span style="display:inline-flex; align-items:center; gap:6px" class="small">${tmAvatar(tmClientName(k.assignee_id))}<span dir="auto">${tmEsc(tmClientName(k.assignee_id))}</span></span>
              <span style="display:inline-flex; gap:4px">
                ${idx > 0 ? `<button class="tm-ib" data-act="move" data-dir="-1" data-pid="${tmEsc(p.id)}" data-tid="${tmEsc(k.id)}">◀</button>` : ''}
                ${idx < 2 ? `<button class="tm-ib" data-act="move" data-dir="1" data-pid="${tmEsc(p.id)}" data-tid="${tmEsc(k.id)}">▶</button>` : ''}
                <button class="tm-ib" data-act="edit-task" data-pid="${tmEsc(p.id)}" data-tid="${tmEsc(k.id)}">✎</button>
              </span>
            </div>
            ${k.note ? `<div class="tm-note">📝 <span dir="auto">${tmEsc(k.note)}</span></div>` : ''}
          </div>`).join('')}</div>`;
      }).join('')}</div>`;
    }
    return list.map(k => tmTaskRowHtml(p, k)).join('');
  }
  function tmRefreshTaskList(){
    const p = TM.projects.find(x => x.id === TM.pid);
    const el = document.getElementById('tmTaskList');
    if (p && el) el.innerHTML = tmTaskListHtml(p);
  }

  // ---------- admin: project modal ----------
  function tmRenderColorSwatches(){
    document.getElementById('tmPColors').innerHTML = TM_COLORS.map(c =>
      `<span class="tm-sw ${c === TM.projColor ? 'sel' : ''}" data-color="${c}" style="background:${c}"></span>`).join('');
  }
  function tmOpenProjectModal(pid){
    const p = pid ? TM.projects.find(x => x.id === pid) : null;
    TM.editProject = p ? p.id : null;
    document.getElementById('tmProjectModalTitle').textContent = p ? t('tm_edit_project') : t('tm_new_project_title');
    document.getElementById('tmPName').value = p ? p.name : '';
    document.getElementById('tmPDesc').value = p ? (p.description || '') : '';
    document.getElementById('tmPDue').value = p ? (p.due || '') : '';
    document.getElementById('tmPStatus').innerHTML = TM_PROJECT_STATUSES.map(s =>
      `<option value="${s}" ${(p ? p.status : 'active') === s ? 'selected' : ''}>${t('ps_' + s)}</option>`).join('');
    TM.projColor = p ? tmColor(p.color) : TM_COLORS[TM.projects.length % TM_COLORS.length];
    tmRenderColorSwatches();
    document.getElementById('tmProjectModal').style.display = 'flex';
    setTimeout(() => document.getElementById('tmPName').focus(), 50);
  }
  function tmCloseProjectModal(){ document.getElementById('tmProjectModal').style.display = 'none'; TM.editProject = null; }
  async function tmSaveProject(){
    const name = document.getElementById('tmPName').value.trim();
    if (!name) { alert(t('tm_name_required')); return; }
    const payload = {
      name: name,
      description: document.getElementById('tmPDesc').value.trim(),
      due: document.getElementById('tmPDue').value || '',
      status: document.getElementById('tmPStatus').value,
      color: TM.projColor
    };
    const editing = TM.editProject;
    const j = await tmApi(editing ? '/api/tm/projects/' + encodeURIComponent(editing) : '/api/tm/projects', editing ? 'PUT' : 'POST', payload);
    if (!j) return;
    tmCloseProjectModal();
    if (!editing && j.project) { TM.pid = j.project.id; TM.sub = 'projects'; }
    await tmLoad(true);
    tmToast(t('tm_saved'));
  }
  async function tmDeleteProject(pid){
    if (!confirm(t('tm_delete_project_confirm'))) return;
    const j = await tmApi('/api/tm/projects/' + encodeURIComponent(pid), 'DELETE');
    if (!j) return;
    if (TM.pid === pid) TM.pid = null;
    await tmLoad(true);
  }

  // ---------- admin: task modal ----------
  function tmOpenTaskModal(pid, tid){
    const p = TM.projects.find(x => x.id === pid);
    if (!p) return;
    const k = tid ? p.tasks.find(x => x.id === tid) : null;
    TM.editTask = {pid: pid, tid: k ? k.id : null};
    document.getElementById('tmTaskModalTitle').textContent = k ? t('tm_edit_task') : t('tm_new_task');
    document.getElementById('tmTaskModalProject').textContent = p.name;
    document.getElementById('tmTTitle').value = k ? k.title : '';
    document.getElementById('tmTDesc').value = k ? (k.description || '') : '';
    document.getElementById('tmTDue').value = k ? (k.due || '') : '';
    document.getElementById('tmTPriority').innerHTML = TM_PRIORITIES.map(s =>
      `<option value="${s}" ${(k ? k.priority : 'medium') === s ? 'selected' : ''}>${t('pr_' + s)}</option>`).join('');
    const stWrap = document.getElementById('tmTStatusWrap');
    stWrap.style.display = k ? '' : 'none';
    document.getElementById('tmTStatus').innerHTML = TM_STATUSES.map(s =>
      `<option value="${s}" ${(k ? k.status : 'todo') === s ? 'selected' : ''}>${t(TM_STATUS_KEY[s])}</option>`).join('');
    const chips = document.getElementById('tmTAssignees');
    const sel = document.getElementById('tmTAssigneeSel');
    const hint = document.getElementById('tmTAssignHint');
    if (k) {
      chips.style.display = 'none';
      sel.style.display = '';
      let opts = `<option value="">${t('tm_unassigned')}</option>` + TM.clients.map(c =>
        `<option value="${tmEsc(c.id)}" ${k.assignee_id === c.id ? 'selected' : ''}>${tmEsc(c.username)}</option>`).join('');
      if (k.assignee_id && !TM.clients.find(c => c.id === k.assignee_id)) opts += `<option value="${tmEsc(k.assignee_id)}" selected disabled>${t('tm_deleted_client')}</option>`;
      sel.innerHTML = opts;
      hint.textContent = '';
    } else {
      sel.style.display = 'none';
      chips.style.display = '';
      chips.innerHTML = TM.clients.length ? TM.clients.map(c =>
        `<label class="tm-asg">${tmAvatar(c.username)}<input type="checkbox" value="${tmEsc(c.id)}"><span dir="auto">${tmEsc(c.username)}</span></label>`).join('')
        : `<div class="small">${t('tm_no_clients_hint')}</div>`;
      hint.textContent = TM.clients.length ? t('tm_assign_hint') : '';
    }
    document.getElementById('tmTaskModal').style.display = 'flex';
    setTimeout(() => document.getElementById('tmTTitle').focus(), 50);
  }
  function tmCloseTaskModal(){ document.getElementById('tmTaskModal').style.display = 'none'; TM.editTask = null; }
  async function tmSaveTask(){
    const e = TM.editTask;
    if (!e) return;
    const title = document.getElementById('tmTTitle').value.trim();
    if (!title) { alert(t('tm_title_required')); return; }
    const payload = {
      title: title,
      description: document.getElementById('tmTDesc').value.trim(),
      priority: document.getElementById('tmTPriority').value,
      due: document.getElementById('tmTDue').value || ''
    };
    let j;
    if (e.tid) {
      payload.status = document.getElementById('tmTStatus').value;
      payload.assignee_id = document.getElementById('tmTAssigneeSel').value || null;
      j = await tmApi('/api/tm/projects/' + encodeURIComponent(e.pid) + '/tasks/' + encodeURIComponent(e.tid), 'PUT', payload);
    } else {
      payload.assignee_ids = Array.prototype.map.call(document.querySelectorAll('#tmTAssignees input:checked'), i => i.value);
      j = await tmApi('/api/tm/projects/' + encodeURIComponent(e.pid) + '/tasks', 'POST', payload);
    }
    if (!j) return;
    tmCloseTaskModal();
    await tmLoad(true);
    tmToast(t('tm_saved'));
  }
  async function tmSetTaskStatus(pid, tid, status){
    const j = await tmApi('/api/tm/projects/' + encodeURIComponent(pid) + '/tasks/' + encodeURIComponent(tid), 'PUT', {status: status});
    if (j) await tmLoad(true);
  }
  async function tmDeleteTask(pid, tid){
    if (!confirm(t('tm_delete_task_confirm'))) return;
    const j = await tmApi('/api/tm/projects/' + encodeURIComponent(pid) + '/tasks/' + encodeURIComponent(tid), 'DELETE');
    if (j) await tmLoad(true);
  }
  function tmFindTask(pid, tid){
    const p = TM.projects.find(x => x.id === pid);
    return p ? p.tasks.find(x => x.id === tid) : null;
  }

  // ---------- admin: event wiring ----------
  function tmWireAdmin(){
    const body = document.getElementById('tmBody');
    body.addEventListener('click', function(ev){
      const el = ev.target.closest('[data-act]');
      if (!el) return;
      const act = el.dataset.act, pid = el.dataset.pid, tid = el.dataset.tid;
      if (act === 'select' || act === 'status-select') return;
      if (act === 'open-project') { TM.pid = pid; TM.tq = ''; TM.tstatus = 'all'; TM.tassignee = 'all'; tmRender(); window.scrollTo({top:0, behavior:'smooth'}); }
      else if (act === 'back') { TM.pid = null; TM.sub = 'projects'; tmRender(); }
      else if (act === 'new-project') tmOpenProjectModal(null);
      else if (act === 'edit-project') tmOpenProjectModal(pid);
      else if (act === 'delete-project') tmDeleteProject(pid);
      else if (act === 'new-task') tmOpenTaskModal(pid, null);
      else if (act === 'edit-task') tmOpenTaskModal(pid, tid);
      else if (act === 'delete-task') tmDeleteTask(pid, tid);
      else if (act === 'toggle-done') { const k = tmFindTask(pid, tid); if (k) tmSetTaskStatus(pid, tid, k.status === 'done' ? 'todo' : 'done'); }
      else if (act === 'move') {
        const k = tmFindTask(pid, tid);
        if (k) { const i = TM_STATUSES.indexOf(k.status) + parseInt(el.dataset.dir, 10); if (i >= 0 && i < 3) tmSetTaskStatus(pid, tid, TM_STATUSES[i]); }
      }
      else if (act === 'layout') { TM.layout = el.dataset.l; tmRender(); }
      else if (act === 'toggle-client') { TM.openClients[el.dataset.cid] = !TM.openClients[el.dataset.cid]; tmRender(); }
      else if (act === 'goto-client') { TM.sub = 'clients'; TM.openClients[el.dataset.cid] = true; TM.pid = null; tmRender(); }
    });
    body.addEventListener('change', function(ev){
      const el = ev.target;
      if (el.dataset && el.dataset.act === 'status-select') { el.blur(); tmSetTaskStatus(el.dataset.pid, el.dataset.tid, el.value); return; }
      if (el.id === 'tmPFilter') { TM.pfilter = el.value; document.getElementById('tmProjGrid').innerHTML = tmProjectCardsHtml(); }
      else if (el.id === 'tmTStatusF') { TM.tstatus = el.value; tmRefreshTaskList(); }
      else if (el.id === 'tmTAssigneeF') { TM.tassignee = el.value; tmRefreshTaskList(); }
    });
    body.addEventListener('input', function(ev){
      const el = ev.target;
      if (el.id === 'tmPSearch') { TM.pq = el.value; document.getElementById('tmProjGrid').innerHTML = tmProjectCardsHtml(); }
      else if (el.id === 'tmTSearch') { TM.tq = el.value; tmRefreshTaskList(); }
    });
    document.getElementById('tmSubnav').addEventListener('click', function(ev){
      const b = ev.target.closest('.tm-sub');
      if (!b) return;
      TM.sub = b.dataset.sub; TM.pid = null; tmRender();
    });
    document.getElementById('tmNewProjectBtn').addEventListener('click', () => tmOpenProjectModal(null));
    document.getElementById('tmRefreshBtn').addEventListener('click', () => tmLoad(true));
    document.getElementById('tmPSave').addEventListener('click', tmSaveProject);
    document.getElementById('tmTSave').addEventListener('click', tmSaveTask);
    document.getElementById('tmPColors').addEventListener('click', function(ev){
      const sw = ev.target.closest('.tm-sw');
      if (!sw) return;
      TM.projColor = sw.dataset.color; tmRenderColorSwatches();
    });
    document.getElementById('tmTAssignees').addEventListener('change', function(ev){
      const lab = ev.target.closest('.tm-asg');
      if (lab) lab.classList.toggle('on', ev.target.checked);
    });
    ['tmPName'].forEach(id => document.getElementById(id).addEventListener('keydown', e => { if (e.key === 'Enter') tmSaveProject(); }));
    document.getElementById('tmTTitle').addEventListener('keydown', e => { if (e.key === 'Enter') tmSaveTask(); });
    document.addEventListener('keydown', e => {
      if (e.key === 'Escape') { tmCloseProjectModal(); tmCloseTaskModal(); }
    });
  }

  // ---------- client: My Tasks ----------
  function myBusy(){
    const a = document.activeElement;
    const v = document.getElementById('myTasksView');
    return !!(a && a.tagName === 'INPUT' && v && v.contains(a));
  }
  async function loadMyTasks(){
    try {
      const res = await fetch('/api/my_tasks');
      if (!res.ok) return;
      const j = await res.json();
      MY.isClient = !!j.is_client;
      MY.tasks = j.tasks || [];
      MY.loaded = true;
      const tab = document.getElementById('viewTabMy');
      if (tab) tab.style.display = MY.isClient ? '' : 'none';
      if (MY.isClient) document.getElementById('viewTabs').style.display = '';
      const open = MY.tasks.filter(k => k.status !== 'done').length;
      const b = document.getElementById('myTabBadge');
      if (b) { b.textContent = String(open); b.style.display = open ? '' : 'none'; }
      if (TM.view === 'mytasks' && !myBusy()) myRender();
    } catch(e){}
  }
  function myTaskHtml(k){
    const act = [];
    if (k.status === 'todo') {
      act.push(`<button class="tm-ib" data-act="my-status" data-s="in_progress" data-pid="${tmEsc(k.project_id)}" data-tid="${tmEsc(k.id)}">▶ ${t('tm_start')}</button>`);
      act.push(`<button class="tm-ib ok" data-act="my-status" data-s="done" data-pid="${tmEsc(k.project_id)}" data-tid="${tmEsc(k.id)}">✓ ${t('tm_mark_done')}</button>`);
    } else if (k.status === 'in_progress') {
      act.push(`<button class="tm-ib ok" data-act="my-status" data-s="done" data-pid="${tmEsc(k.project_id)}" data-tid="${tmEsc(k.id)}">✓ ${t('tm_mark_done')}</button>`);
      act.push(`<button class="tm-ib" data-act="my-status" data-s="todo" data-pid="${tmEsc(k.project_id)}" data-tid="${tmEsc(k.id)}">↩ ${t('st_todo')}</button>`);
    } else {
      act.push(`<button class="tm-ib" data-act="my-status" data-s="todo" data-pid="${tmEsc(k.project_id)}" data-tid="${tmEsc(k.id)}">↩ ${t('tm_reopen')}</button>`);
    }
    return `<div class="tm-task ${k.status === 'done' ? 'is-done' : ''}" style="--tc:${TM_PRIO_COLOR[k.priority] || '#94a3b8'}">
      <button class="tm-check ${k.status}" data-act="my-toggle" data-pid="${tmEsc(k.project_id)}" data-tid="${tmEsc(k.id)}" title="${tmEsc(t('tm_toggle_done'))}">${k.status === 'done' ? '✓' : ''}</button>
      <div class="tm-tmain">
        <div class="tm-ttitle" dir="auto">${tmEsc(k.title)}</div>
        ${k.description ? `<div class="small" dir="auto" style="margin-top:2px">${tmEsc(k.description)}</div>` : ''}
        <div class="tm-meta">${tmPrioChip(k)} ${tmStatusChip(k)} ${tmDueChip(k)}${k.status === 'done' && k.completed_at ? ` <span class="tm-chip green">✓ ${tmEsc(new Date(k.completed_at * 1000).toLocaleString())}</span>` : ''}</div>
        <input class="tm-input" type="text" maxlength="500" style="margin-top:8px; padding:7px 12px; font-size:13px" data-act="my-note" data-pid="${tmEsc(k.project_id)}" data-tid="${tmEsc(k.id)}" value="${tmEsc(k.note || '')}" placeholder="${tmEsc(t('tm_add_note'))}">
      </div>
      <div class="tm-actions">${act.join('')}</div>
    </div>`;
  }
  function myRender(){
    const body = document.getElementById('myTasksBody');
    if (!body) return;
    const tasks = MY.tasks;
    if (!tasks.length) { body.innerHTML = tmEmpty('🎉', t('tm_no_my_tasks')); return; }
    const c = tmCounts(tasks);
    const filters = [['all','tm_all',c.total],['todo','st_todo',c.todo],['in_progress','st_in_progress',c.prog],['done','st_done',c.done],['overdue','tm_overdue',c.overdue]];
    const list = tasks.filter(k => MY.filter === 'all' ? true : (MY.filter === 'overdue' ? tmIsOverdue(k) : k.status === MY.filter));
    // group by project (keep first-seen order)
    const order = [], groups = {};
    tasks.forEach(k => { if (!groups[k.project_id]) { groups[k.project_id] = []; order.push(k.project_id); } });
    const rank = {urgent:0, high:1, medium:2, low:3};
    list.sort((a, b) => {
      if ((a.status === 'done') !== (b.status === 'done')) return a.status === 'done' ? 1 : -1;
      if (rank[a.priority] !== rank[b.priority]) return rank[a.priority] - rank[b.priority];
      return !a.due ? 1 : (!b.due ? -1 : (a.due < b.due ? -1 : 1));
    }).forEach(k => groups[k.project_id].push(k));
    let html = `<div class="tm-hero">
        <div class="tm-ring" style="--p:${c.pct}"><span>${c.pct}%</span></div>
        <div style="flex:1; min-width:220px">
          <div style="font-weight:700; font-size:18px; color:var(--muted)">${t('tm_my_progress')}</div>
          <div class="small">${tmFmt('tm_done_of', {d:c.done, t:c.total})}${c.overdue ? ` · <span style="color:var(--tm-red)">${c.overdue} ${t('tm_overdue')}</span>` : ''}</div>
          ${tmBar(c, true)}
        </div>
      </div>
      <div class="tm-filters">${filters.map(f => `<button class="tm-fchip ${MY.filter === f[0] ? 'on' : ''}" data-act="my-filter" data-f="${f[0]}">${t(f[1])} (${f[2]})</button>`).join('')}</div>`;
    if (!list.length) html += tmEmpty('🔎', t('tm_no_match'));
    order.forEach(pid => {
      const items = groups[pid];
      if (!items.length) return;
      const all = tasks.filter(k => k.project_id === pid);
      const pc = tmCounts(all);
      const first = all[0];
      html += `<div class="tm-group-h"><span class="tm-dot" style="background:${tmColor(first.project_color)}"></span><span dir="auto">${tmEsc(first.project_name)}</span>
        ${first.project_status === 'on_hold' ? `<span class="tm-chip amber">⏸ ${t('ps_on_hold')}</span>` : ''}
        <span class="small" style="font-weight:400">${tmFmt('tm_done_of', {d:pc.done, t:pc.total})}</span></div>` + items.map(myTaskHtml).join('');
    });
    body.innerHTML = html;
  }
  async function mySetStatus(pid, tid, status){
    try {
      const r = await fetch('/api/my_tasks/' + encodeURIComponent(pid) + '/' + encodeURIComponent(tid), {
        method: 'POST', headers: {'Content-Type': 'application/json'}, body: JSON.stringify({status: status})
      });
      if (!r.ok) { alert(t('task_update_failed')); return; }
      if (status === 'done') tmToast(t('tm_nice_job'));
      await loadMyTasks();
    } catch(e){ alert(t('task_update_failed')); }
  }
  function tmWireClient(){
    const body = document.getElementById('myTasksBody');
    body.addEventListener('click', function(ev){
      const el = ev.target.closest('[data-act]');
      if (!el) return;
      const act = el.dataset.act;
      if (act === 'my-status') mySetStatus(el.dataset.pid, el.dataset.tid, el.dataset.s);
      else if (act === 'my-toggle') {
        const k = MY.tasks.find(x => x.id === el.dataset.tid);
        if (k) mySetStatus(el.dataset.pid, el.dataset.tid, k.status === 'done' ? 'todo' : 'done');
      }
      else if (act === 'my-filter') { MY.filter = el.dataset.f; myRender(); }
    });
    body.addEventListener('change', async function(ev){
      const el = ev.target;
      if (!el.dataset || el.dataset.act !== 'my-note') return;
      try {
        const r = await fetch('/api/my_tasks/' + encodeURIComponent(el.dataset.pid) + '/' + encodeURIComponent(el.dataset.tid), {
          method: 'POST', headers: {'Content-Type': 'application/json'}, body: JSON.stringify({note: el.value})
        });
        if (r.ok) { tmToast(t('tm_note_saved')); loadMyTasks(); } else alert(t('task_update_failed'));
      } catch(e){ alert(t('task_update_failed')); }
    });
    document.getElementById('myTasksRefreshBtn').addEventListener('click', loadMyTasks);
  }

  // ---------- init ----------
  function tmInit(){
    if (TM.inited) return;
    TM.inited = true;
    document.querySelectorAll('.view-tab').forEach(b => b.addEventListener('click', () => tmSwitchView(b.dataset.view)));
    tmWireClient();
    if (window.SERVER_IS_ADMIN) {
      document.getElementById('viewTabTm').style.display = '';
      document.getElementById('viewTabs').style.display = '';
      tmWireAdmin();
      tmLoad(false);
      setInterval(() => { if (!document.hidden) tmLoad(false); }, 15000);
      let saved = null;
      try { saved = sessionStorage.getItem('ui-view'); } catch(e){}
      if (saved === 'tm') tmSwitchView('tm');
    }
    // Clients: refresh their task list periodically so newly assigned tasks appear.
    setInterval(() => { if (!document.hidden && (!MY.loaded || MY.isClient)) loadMyTasks(); }, 15000);
  }

  // ==================== MOUNT STATUS POLLING ====================
  (function(){
    let lastMounted = null;
    async function initMountState(){
      try {
        const r = await fetch('/api/mount_status');
        if(r.ok) {
          const j = await r.json();
          lastMounted = !!j.mounted;
        }
      } catch(e){}
    }
    async function checkMount(){
      try {
        const r = await fetch('/api/mount_status', {cache: 'no-store'});
        if(r.ok) {
          const j = await r.json();
          const nowMounted = !!j.mounted;
          if(lastMounted !== null && nowMounted !== lastMounted) {
            location.reload();
          }
          lastMounted = nowMounted;
        }
      } catch(e){}
    }
    initMountState().then(()=>{ setInterval(checkMount, 1500); });
  })();

  let currentPath = '/';
  let CURRENT_SETTINGS = {
    allow_delete: true,
    allow_rename: true,
    allow_upload: true,
    allow_download: true,
    allow_mkdir: true,
    allow_multiselect: true,
    allow_search: true,
    allow_show_files_when_download_disabled: true,
    allow_client_calls: true,
    admin_user: 'elexify',
    hotspot_ssid: '',
    hotspot_psk: '',
    network_mode: 'hotspot',
    wifi_ssid: '',
    wifi_psk: ''
  };

  // متغیرهای مربوط به انتخاب چندگانه
  let selectedItems = new Set();
  let currentEntries = [];

  function esc(s){ return encodeURIComponent(s); }
  function fmtBytes(bytes){
    if(!bytes || bytes===0) return '0 B';
    const units = ['B', 'KB', 'MB', 'GB', 'TB'];
    let i = Math.floor(Math.log(bytes) / Math.log(1024));
    return (bytes / Math.pow(1024, i)).toFixed(1) + ' ' + units[i];
  }

  function pathFromHash(){
    try {
      const h = decodeURIComponent(location.hash || '');
      if(!h) return '/';
      return h.startsWith('#') ? (h.substring(1) || '/') : (h || '/');
    } catch(e){ return '/'; }
  }

  async function fetchSettings(){
    try {
      const res = await fetch('/api/settings');
      if(res.ok) {
        const obj = await res.json();
        CURRENT_SETTINGS = Object.assign({}, CURRENT_SETTINGS, obj);
      } else {
        console.warn('settings fetch failed with status', res.status);
      }
    } catch(e){
      console.warn('settings fetch failed', e);
    } finally {
      // Always sync the UI, even on failure, so the switches/buttons never
      // get stuck showing the raw (unchecked/enabled) HTML defaults instead
      // of a value that reflects CURRENT_SETTINGS.
      applySettingsToUI();
      // Also refresh network status display
      refreshNetworkStatus();
      // Refresh client login button state
      updateClientLoginUI();
    }
  }

  function applySettingsToUI(){
    document.getElementById('fileInput').disabled = !CURRENT_SETTINGS.allow_upload;
    document.getElementById('uploadBtn').disabled = !CURRENT_SETTINGS.allow_upload;
    document.getElementById('mkdirBtn').disabled = !CURRENT_SETTINGS.allow_mkdir;
    document.getElementById('newFolderName').disabled = !CURRENT_SETTINGS.allow_mkdir;
    document.getElementById('searchInput').disabled = !CURRENT_SETTINGS.allow_search;
    document.getElementById('searchBtn').disabled = !CURRENT_SETTINGS.allow_search;
    if(!CURRENT_SETTINGS.allow_search){
      document.getElementById('searchInput').placeholder = t('search_disabled');
      exitSearchMode();
    } else {
      document.getElementById('searchInput').placeholder = t('search_placeholder');
    }
    updateMultiSelectVisibility();

    const map = {
      upload:'allow_upload',
      download:'allow_download',
      rename:'allow_rename',
      delete:'allow_delete',
      mkdir:'allow_mkdir',
      multiselect:'allow_multiselect',
      search:'allow_search',
      show_files_when_disabled:'allow_show_files_when_download_disabled',
      client_calls:'allow_client_calls'
    };
    Object.keys(map).forEach(k=>{
      const inputEl = document.getElementById('opt_' + k);
      const labelEl = document.getElementById('switch_' + k);
      if(inputEl && labelEl){
        inputEl.checked = !!CURRENT_SETTINGS[map[k]];
        if(inputEl.checked) labelEl.classList.add('on');
        else labelEl.classList.remove('on');
        inputEl.onchange = ()=>{
          if(inputEl.checked) labelEl.classList.add('on');
          else labelEl.classList.remove('on');
        }
      }
    });

    // Network mode
    const modeSelect = document.getElementById('networkModeSelect');
    if (modeSelect) {
      modeSelect.value = CURRENT_SETTINGS.network_mode || 'hotspot';
      toggleNetworkConfig(CURRENT_SETTINGS.network_mode === 'wifi');
    }
    // Populate wifi fields
    document.getElementById('wifi_ssid').value = CURRENT_SETTINGS.wifi_ssid || '';
    document.getElementById('wifi_psk').value = CURRENT_SETTINGS.wifi_psk || '';
    // Show current hotspot settings
    document.getElementById('currentHotspotSSID').textContent = CURRENT_SETTINGS.hotspot_ssid || '-';
    document.getElementById('currentHotspotPSK').textContent = CURRENT_SETTINGS.hotspot_psk ? '••••••••' : '-';
  }

  function updateMultiSelectVisibility() {
    const selectAllCheckbox = document.getElementById('selectAllCheckbox');
    const multiSelectBar = document.getElementById('multiSelectBar');
    if (CURRENT_SETTINGS.allow_multiselect) {
      selectAllCheckbox.style.display = '';
      multiSelectBar.style.display = 'flex';
    } else {
      selectAllCheckbox.style.display = 'none';
      multiSelectBar.style.display = 'none';
      selectedItems.clear();
      document.getElementById('selectedCount').textContent = '0';
    }
  }

  function updateCheckboxes() {
      document.querySelectorAll('.item-checkbox').forEach(cb => {
          cb.checked = selectedItems.has(cb.dataset.name);
      });
      const allCheckboxes = document.querySelectorAll('.item-checkbox');
      const checkedCheckboxes = document.querySelectorAll('.item-checkbox:checked');
      const selectAllCheckbox = document.getElementById('selectAllCheckbox');
      if (allCheckboxes.length > 0) {
          selectAllCheckbox.checked = allCheckboxes.length === checkedCheckboxes.length;
          selectAllCheckbox.indeterminate = checkedCheckboxes.length > 0 && checkedCheckboxes.length < allCheckboxes.length;
      } else {
          selectAllCheckbox.checked = false;
          selectAllCheckbox.indeterminate = false;
      }
      document.getElementById('selectedCount').textContent = selectedItems.size;
      // update the label next to count
      const selLabel = document.querySelector('#multiSelectBar span[data-i18n="selected_count"]');
      if (selLabel) selLabel.innerText = t('selected_count');
  }

  function toggleItem(name, checked) {
      if (checked) {
          selectedItems.add(name);
      } else {
          selectedItems.delete(name);
      }
      updateCheckboxes();
  }

  async function loadList(path='/'){
    if(!path.startsWith('/')) path = '/' + path;
    currentPath = path;
    location.hash = encodeURIComponent(currentPath);
    
    document.getElementById('filesBody').innerHTML = `<tr><td colspan="4" class="muted">${t('loading')}</td></tr>`;
    document.getElementById('backBtn').classList.toggle('disabled', currentPath === '/');

    try{
      const res = await fetch('/api/list?dir=' + esc(path));
      const obj = await res.json();
      const body = document.getElementById('filesBody');
      body.innerHTML = '';

      currentEntries = obj.entries || [];
      selectedItems.clear();

      if(!obj.entries || obj.entries.length === 0) {
        body.innerHTML = `<tr><td colspan="4" class="muted">${t('empty_folder')}</td></tr>`;
      } else {
        obj.entries.forEach(e => {
            const tr = document.createElement('tr');
            const nameEsc = esc(e.name);
            
            const nameHtml = e.isdir 
                ? `<span style="color:var(--accent);cursor:pointer" onclick="openDir('${nameEsc}')">📁 ${e.name}</span>`
                : CURRENT_SETTINGS.allow_download 
                    ? `<a href="/download?file=${esc((currentPath === '/' ? '/' + e.name : currentPath + '/' + e.name))}&client_ts=${Date.now()}" style="color:var(--accent);text-decoration:none">📄 ${e.name}</a>`
                    : `<span>📄 ${e.name}</span>`;

            tr.innerHTML = `
                <td style="width: 40px;">
                    <input type="checkbox" class="item-checkbox" data-name="${nameEsc}" style="cursor: pointer;" ${CURRENT_SETTINGS.allow_multiselect ? '' : 'disabled'}>
                </td>
                <td>${nameHtml}</td>
                <td>${e.isdir ? t('folder') : fmtBytes(e.size)}</td>
                <td class="actions">
                    ${e.isdir ? `<button class="btn ghost" onclick="openDir('${nameEsc}')">${t('open')}</button>` : ''}
                    <button class="btn ghost ${!CURRENT_SETTINGS.allow_rename ? 'disabled' : ''}" onclick="renameItem('${nameEsc}')">${t('rename')}</button>
                    <button class="btn ghost ${!CURRENT_SETTINGS.allow_delete ? 'disabled' : ''}" onclick="del('${nameEsc}')">${t('delete')}</button>
                </td>
            `;
            
            const checkbox = tr.querySelector('.item-checkbox');
            checkbox.addEventListener('change', (e) => {
                toggleItem(checkbox.dataset.name, checkbox.checked);
            });
            
            body.appendChild(tr);
        });
      }

      updateCheckboxes();

      document.getElementById('sdInfo').textContent = obj.sdinfo || 'No USB mounted';
      document.getElementById('mountStatus').textContent = obj.sdinfo ? (obj.sdinfo.split("\n")[0] || '') : '';
      
      try {
        const info = obj.sdinfo || '';
        const totalMatch = info.match(/Total Size:\s*([\d\.]+)\s*(GB|MB|KB|B)/i);
        const usedMatch = info.match(/Used:\s*([\d\.]+)\s*(GB|MB|KB|B)/i);
        if (totalMatch && usedMatch) {
          const sizes = {B:1, KB:1024, MB:1024**2, GB:1024**3};
          const totalBytes = parseFloat(totalMatch[1]) * sizes[totalMatch[2].toUpperCase()];
          const usedBytes = parseFloat(usedMatch[1]) * sizes[usedMatch[2].toUpperCase()];
          const pct = Math.min(100, (usedBytes / totalBytes) * 100);
          document.getElementById('sdProgressBar').style.width = pct.toFixed(1) + '%';
        }
      } catch(e){}

      // Client upload space (quota)
      try {
        window.CLIENT_QUOTA = obj.quota || null;
        const q = window.CLIENT_QUOTA;
        if (q && q.enforced) {
          const sd = document.getElementById('sdInfo');
          if (q.active) {
            sd.textContent += `\n${t('quota_your_space')}: ${fmtBytes(q.used_bytes)} / ${fmtBytes(q.quota_bytes)} (${fmtBytes(q.remaining_bytes)} ${t('quota_free')})`;
            const pq = q.quota_bytes ? Math.min(100, q.used_bytes / q.quota_bytes * 100) : 100;
            document.getElementById('sdProgressBar').style.width = pq.toFixed(1) + '%';
          } else {
            sd.textContent += `\n${t('quota_blocked_msg')}`;
          }
        }
      } catch(e){}
    }catch(e){
      document.getElementById('filesBody').innerHTML = `<tr><td colspan="4" class="muted">${t('loading')} Error</td></tr>`;
    }
  }

  function openDir(nameEsc){
    const name = decodeURIComponent(nameEsc);
    const next = currentPath === '/' ? '/' + name : currentPath + '/' + name;
    loadList(next);
  }

  // ==================== FILE SEARCH ====================
  let isSearchMode = false;

  function renderSearchRows(entries){
    const body = document.getElementById('filesBody');
    body.innerHTML = '';
    if(!entries || entries.length === 0){
      body.innerHTML = `<tr><td colspan="4" class="muted">${t('no_search_results')}</td></tr>`;
      return;
    }
    entries.forEach(e => {
      const tr = document.createElement('tr');
      const dirEsc = esc(e.dir || '/');
      const nameHtml = e.isdir
          ? `<span style="color:var(--accent);cursor:pointer" onclick="openSearchDir('${dirEsc}','${esc(e.name)}')">📁 ${e.name}</span>`
          : CURRENT_SETTINGS.allow_download
              ? `<a href="/download?file=${esc(e.path)}&client_ts=${Date.now()}" style="color:var(--accent);text-decoration:none">📄 ${e.name}</a>`
              : `<span>📄 ${e.name}</span>`;
      tr.innerHTML = `
          <td style="width: 40px;"></td>
          <td>${nameHtml}<div class="small muted" style="margin-top:2px">${e.path}</div></td>
          <td>${e.isdir ? t('folder') : fmtBytes(e.size)}</td>
          <td class="actions">
              ${e.isdir ? `<button class="btn ghost" onclick="openSearchDir('${dirEsc}','${esc(e.name)}')">${t('open')}</button>` : ''}
          </td>
      `;
      body.appendChild(tr);
    });
  }

  function openSearchDir(parentDirEsc, nameEsc){
    const parentDir = decodeURIComponent(parentDirEsc);
    const name = decodeURIComponent(nameEsc);
    const next = parentDir === '/' ? '/' + name : parentDir + '/' + name;
    exitSearchMode();
    loadList(next);
  }

  async function doSearch(){
    if(!CURRENT_SETTINGS.allow_search) return alert(t('search_disabled'));
    const q = document.getElementById('searchInput').value.trim();
    if(!q){ exitSearchMode(); return; }

    isSearchMode = true;
    document.getElementById('clearSearchBtn').style.display = '';
    const statusEl = document.getElementById('searchStatus');
    statusEl.style.display = '';
    statusEl.textContent = t('searching');
    document.getElementById('filesBody').innerHTML = `<tr><td colspan="4" class="muted">${t('searching')}</td></tr>`;

    try{
      const res = await fetch('/api/search?q=' + esc(q) + '&dir=' + esc(currentPath));
      const obj = await res.json();
      if(!obj.ok){
        statusEl.textContent = obj.msg || t('search_disabled');
        renderSearchRows([]);
        return;
      }
      renderSearchRows(obj.entries || []);
      const count = (obj.entries || []).length;
      statusEl.textContent = t('search_results_for').replace('%s', q) + ' — ' + t('search_results_count').replace('%s', count) + (obj.truncated ? ' (+)' : '');
    } catch(e){
      statusEl.textContent = t('req_failed');
      renderSearchRows([]);
    }
  }

  function exitSearchMode(){
    isSearchMode = false;
    document.getElementById('searchInput').value = '';
    document.getElementById('clearSearchBtn').style.display = 'none';
    document.getElementById('searchStatus').style.display = 'none';
    loadList(currentPath);
  }

  function closeSettings(){ document.getElementById('settingsModal').style.display = 'none'; }
  function closeLoginSettings(){ document.getElementById('loginSettingsModal').style.display = 'none'; }
  function closeHotspotSettings(){ document.getElementById('hotspotSettingsModal').style.display = 'none'; }
  function closeUpdateModal(){ document.getElementById('updateModal').style.display = 'none'; }

  // Upload conflict modal: askUploadConflict() opens it and returns a Promise
  // that resolves to 'replace' | 'keep' | 'cancel' once the user picks a button.
  let _uploadConflictResolver = null;
  function askUploadConflict(filename){
    return new Promise((resolve) => {
      _uploadConflictResolver = resolve;
      document.getElementById('uploadConflictText').textContent = t('file_exists_msg').replace('%s', filename);
      document.getElementById('uploadConflictModal').style.display = 'flex';
    });
  }
  function resolveUploadConflict(choice){
    document.getElementById('uploadConflictModal').style.display = 'none';
    if(_uploadConflictResolver){
      const resolveFn = _uploadConflictResolver;
      _uploadConflictResolver = null;
      resolveFn(choice);
    }
  }

  // ==================== NETWORK UI HELPERS ====================
  function toggleNetworkConfig(showWifi) {
    const hotspotConfig = document.getElementById('hotspotConfig');
    const wifiConfig = document.getElementById('wifiConfig');
    if (showWifi) {
      hotspotConfig.style.display = 'none';
      wifiConfig.style.display = 'block';
    } else {
      hotspotConfig.style.display = 'block';
      wifiConfig.style.display = 'none';
    }
  }

    async function refreshNetworkStatus() {
    try {
        const res = await fetch('/api/network_status');
        if (!res.ok) return;
        const data = await res.json();
        const ip = data.ip || '-';
        document.getElementById('currentIP').textContent = ip !== '-' ? ip + ':5000' : '-';
        let statusText = data.status || '-';
        if (statusText === 'connected') statusText = t('connected');
        else if (statusText === 'disconnected') statusText = t('disconnected');
        else if (statusText === 'fallback_hotspot') statusText = t('fallback_hotspot');
        document.getElementById('networkStatus').textContent = statusText;
    } catch(e) {
        console.warn('Failed to refresh network status', e);
    }
    }

  // ==================== WIFI SCAN ====================
  async function scanWifi() {
    const resultsDiv = document.getElementById('wifiScanResults');
    resultsDiv.style.display = 'block';
    resultsDiv.innerHTML = t('scanning') || 'Scanning...';
    try {
      const res = await fetch('/api/wifi_scan');
      if (!res.ok) throw new Error('Scan failed');
      const data = await res.json();
      if (!data.ok) {
        resultsDiv.innerHTML = t('wifi_scan_failed') + ': ' + (data.msg || '');
        return;
      }
      const networks = data.networks || [];
      if (!networks.length) {
        resultsDiv.innerHTML = 'No networks found';
        return;
      }
      // Render as clickable list
      resultsDiv.innerHTML = networks.map(n => `
        <div style="padding: 6px 8px; cursor:pointer; border-bottom:1px solid var(--border-light); display:flex; justify-content:space-between; align-items:center;" onclick="document.getElementById('wifi_ssid').value='${n.ssid.replace(/'/g, "\\'")}'; document.getElementById('wifiScanResults').style.display='none';">
          <span>${n.ssid}</span>
          <span class="muted" style="font-size:12px;">${n.signal}%</span>
        </div>
      `).join('');
    } catch(e) {
      resultsDiv.innerHTML = t('wifi_scan_failed');
    }
  }

  // ==================== SAVE NETWORK SETTINGS ====================
  async function saveNetworkSettings() {
    const mode = document.getElementById('networkModeSelect').value;
    const wifiSsid = document.getElementById('wifi_ssid').value.trim();
    const wifiPsk = document.getElementById('wifi_psk').value;
    // Validate: if mode is wifi, ssid must be provided
    if (mode === 'wifi' && !wifiSsid) {
      alert(t('no_wifi_ssid'));
      return false;
    }

    const payload = {
      network_mode: mode,
      wifi_ssid: wifiSsid,
      wifi_psk: wifiPsk
    };
    try {
      const res = await fetch('/api/settings/network', {
        method: 'POST',
        headers: { 'Content-Type': 'application/json' },
        body: JSON.stringify(payload)
      });
      const data = await res.json();
      if (!data.ok) {
        alert(t('save_failed') + ': ' + (data.msg || ''));
        return false;
      }
      // Update current settings
      CURRENT_SETTINGS.network_mode = mode;
      CURRENT_SETTINGS.wifi_ssid = wifiSsid;
      CURRENT_SETTINGS.wifi_psk = wifiPsk;
      // Refresh status and UI
      refreshNetworkStatus();
      alert(t('network_mode_saved'));
      return true;
    } catch(e) {
      alert(t('save_failed'));
      return false;
    }
  }

  // ==================== CLIENT LOGIN / LOGOUT ====================
  function openClientLogin() {
    document.getElementById('clientLoginModal').style.display = 'flex';
    document.getElementById('clientLoginUser').value = '';
    document.getElementById('clientLoginPass').value = '';
  }

  function closeClientLogin() {
    document.getElementById('clientLoginModal').style.display = 'none';
  }

  async function performClientLogin() {
    const username = document.getElementById('clientLoginUser').value.trim();
    const password = document.getElementById('clientLoginPass').value;
    if (!username || !password) {
      alert('Please enter username and password.');
      return;
    }
    try {
      const res = await fetch('/client_login', {
        method: 'POST',
        headers: { 'Content-Type': 'application/json' },
        body: JSON.stringify({ username, password })
      });
      const data = await res.json();
      if (data.ok) {
        closeClientLogin();
        // Reload page to apply client settings
        location.reload();
      } else {
        let msg = data.msg || t('login_failed');
        if (!data.locked && typeof data.attempts_left === 'number') msg += ` (${data.attempts_left} attempt(s) left)`;
        alert(msg);
      }
    } catch(e) {
      alert(t('login_failed'));
    }
  }

  async function clientLogout() {
    try {
      const res = await fetch('/client_logout', { method: 'POST' });
      if (res.ok) location.reload();
      else alert('Logout failed');
    } catch(e) {
      alert('Logout failed');
    }
  }

  let _hbTimer = null;
  function startClientHeartbeat() {
    if (_hbTimer) return;
    const beat = () => {
      if (document.hidden) return;
      fetch('/api/client_heartbeat', { method: 'POST' })
        .then(r => r.json())
        .then(d => { if (d && d.logged_in === false) { clearInterval(_hbTimer); _hbTimer = null; } })
        .catch(() => {});
    };
    beat();
    _hbTimer = setInterval(beat, 20000);
    document.addEventListener('visibilitychange', () => { if (!document.hidden) beat(); });
  }

  function updateClientLoginUI() {
    const btn = document.getElementById('clientLoginBtn');
    // Check if client is logged in by looking for a flag in session? We can fetch /api/client_status.
    // Alternatively, we can check if CURRENT_SETTINGS has a client_id? Not directly.
    // We'll add a simple API to check client login status.
    fetch('/api/client_status')
      .then(res => res.json())
      .then(data => {
        if (data.logged_in) {
          // data-i18n must change too, otherwise the language switch turns the label back into "Client Login"
          btn.setAttribute('data-i18n', 'logout');
          btn.textContent = t('logout');
          btn.onclick = clientLogout;
          startClientHeartbeat();
        } else {
          btn.setAttribute('data-i18n', 'client_login');
          btn.textContent = t('client_login');
          btn.onclick = openClientLogin;
        }
      })
      .catch(() => {
        btn.setAttribute('data-i18n', 'client_login');
        btn.textContent = t('client_login');
        btn.onclick = openClientLogin;
      });
  }

  // ==================== CLIENTS MANAGEMENT (admin) ====================
  // This section handles the "Clients" tab in settings.
  let editingClientId = null;

  // Refresh online/offline status every 15 s while the clients list is on screen
  setInterval(() => {
    const el = document.getElementById('clientsList');
    if (el && el.offsetParent !== null && !document.hidden) loadClientsList();
  }, 15000);

  async function loadClientsList() {
    try {
      const res = await fetch('/api/client_auth');
      if (!res.ok) throw new Error('Failed to fetch clients');
      const data = await res.json();
      const clients = data.clients || [];
      const container = document.getElementById('clientsList');
      if (!clients.length) {
        container.innerHTML = `<div class="muted" style="text-align:center; padding:12px;">${t('no_clients')}</div>`;
        return;
      }
      container.innerHTML = clients.map(c => {
        const pr = c.presence || {};
        const connLabel = pr.conn === 'internet' ? '🌐 Internet' : (pr.conn === 'local' ? '📶 Local' : (pr.conn === 'both' ? '🌐+📶 Internet & Local' : ''));
        const ago = (pr.last_seen_ago == null) ? '' : (pr.last_seen_ago < 60 ? pr.last_seen_ago + 's' : (pr.last_seen_ago < 3600 ? Math.floor(pr.last_seen_ago/60) + 'm' : Math.floor(pr.last_seen_ago/3600) + 'h'));
        const presenceBadge = pr.online
          ? `<span title="${escapeTaskHtml((pr.ips || []).join(', '))}" style="margin-left:8px; padding:2px 6px; border-radius:4px; background:rgba(34,197,94,.15); color:#16a34a; font-size:11px;">● Online · ${connLabel}${pr.devices > 1 ? ' · ' + pr.devices + ' devices' : ''}</span>`
          : `<span style="margin-left:8px; padding:2px 6px; border-radius:4px; background:var(--surface-alt); color:var(--muted-2); font-size:11px;">○ Offline${ago ? ' · last seen ' + ago + ' ago' : ''}</span>`;
        // Back-compat: older clients (or older API responses) may only have
        // the single "root_folder" field instead of the "root_folders" list.
        const folders = (c.root_folders && c.root_folders.length) ? c.root_folders : (c.root_folder ? [c.root_folder] : []);
        const foldersBadge = folders.length
          ? `<span title="Restricted to ${folders.length} folder(s)" style="margin-left:8px; padding:2px 6px; border-radius:4px; background:var(--surface-alt); font-size:11px; color:var(--muted-2);">📁 ${folders.map(f => escapeTaskHtml(f)).join(', ')}</span>`
          : '';
        const q = c.quota || {};
        const quotaBadge = q.active
          ? `<span title="${t('quota_title')}" style="margin-left:8px; padding:2px 6px; border-radius:4px; background:var(--surface-alt); font-size:11px; color:var(--muted-2);">💾 ${fmtBytes(q.used_bytes)} / ${fmtBytes(q.quota_bytes)}</span>`
          : `<span title="${t('quota_title')}" style="margin-left:8px; padding:2px 6px; border-radius:4px; background:rgba(220,38,38,.12); font-size:11px; color:#dc2626;">💾 ${t('quota_not_assigned')}</span>`;
        return `
        <div style="display:flex; justify-content:space-between; align-items:center; padding:6px 0; border-bottom:1px solid var(--border-light);">
          <span>
            <strong>${escapeTaskHtml(c.username)}</strong>
            ${presenceBadge}
            ${quotaBadge}
            ${foldersBadge}
          </span>
          <div>
            <button class="btn btn-sm" onclick="editClient('${c.id}')">✎</button>
            <button class="btn btn-sm" style="color:red; border-color:red;" onclick="deleteClient('${c.id}')">🗑</button>
          </div>
        </div>
      `;
      }).join('');
    } catch(e) {
      console.error(e);
      document.getElementById('clientsList').innerHTML = `<div class="muted" style="text-align:center; padding:12px;">Error loading clients</div>`;
    }
  }

  // ---- Upload space (quota) editor ----
  window._quotaDirty = false;
  function renderQuotaEditor(dev, quota) {
    const info = document.getElementById('quotaDeviceInfo');
    const usage = document.getElementById('clientQuotaUsage');
    const inp = document.getElementById('clientQuotaValue');
    const unit = document.getElementById('clientQuotaUnit');
    window._quotaDirty = false;
    inp.value = '';
    unit.value = 'MB';
    usage.style.color = '';
    if (!dev || !dev.mounted) {
      info.textContent = t('quota_no_memory');
      inp.disabled = true; unit.disabled = true;
    } else {
      info.textContent = `${t('quota_memory')}: ${fmtBytes(dev.capacity)} · ${fmtBytes(dev.free)} ${t('quota_free')} · ${t('quota_allocated')}: ${fmtBytes(dev.allocated)} · ${t('quota_assignable')}: ${fmtBytes(dev.assignable || 0)}`;
      inp.disabled = false; unit.disabled = false;
    }
    if (quota && quota.assigned && quota.active) {
      const mb = quota.quota_bytes / 1048576;
      if (mb >= 1024) { unit.value = 'GB'; inp.value = +(mb / 1024).toFixed(2); }
      else { unit.value = 'MB'; inp.value = +mb.toFixed(2); }
      usage.textContent = `${t('quota_used')}: ${fmtBytes(quota.used_bytes)} / ${fmtBytes(quota.quota_bytes)}`;
    } else {
      usage.textContent = t('quota_none_msg');
      usage.style.color = '#dc2626';
    }
  }

  function openAddClient() {
    editingClientId = null;
    fetch('/api/quota/device').then(r => r.json()).then(d => renderQuotaEditor(d.device, null)).catch(() => renderQuotaEditor(null, null));
    document.getElementById('clientEditTitle').textContent = t('add_client');
    document.getElementById('clientEditUsername').value = '';
    document.getElementById('clientEditPassword').value = '';
    // Set all permissions to checked
    ['upload','download','rename','delete','mkdir','multiselect','search','show_files_when_download_disabled','call'].forEach(p => {
      const id = 'edit_allow_' + p;
      const el = document.getElementById(id);
      if (el) el.checked = true;
    });
    // No folder restriction by default (full USB access, unchanged behavior)
    window._editRootFolders = [];
    renderEditRootFolders();
    document.getElementById('clientEditModal').style.display = 'flex';
  }

  // ==================== Restricted folders picker (Clients tab) ====================
  // Reuses the same /api/list endpoint the main file browser uses. Since
  // this is only reachable by an authenticated admin, it always browses the
  // FULL USB drive (an admin session is never itself folder-restricted),
  // which is exactly what's needed to let the admin pick folders to
  // confine some OTHER (client) account to. Selected folders accumulate in
  // window._editRootFolders (an array) so a client can be assigned any
  // number of folders, not just one.
  let _folderPickerDir = '/';

  function openFolderPicker() {
    _folderPickerDir = '/';
    document.getElementById('folderPickerModal').style.display = 'flex';
    folderPickerLoad(_folderPickerDir);
  }

  function closeFolderPicker() {
    document.getElementById('folderPickerModal').style.display = 'none';
    // The picker is shared with the client editor; always go back to its normal mode/label.
    window._folderPickerTarget = null;
    const selBtn = document.getElementById('folderPickerSelectBtn');
    if (selBtn) selBtn.textContent = t('select_this_folder');
  }

  async function folderPickerLoad(dir) {
    const listEl = document.getElementById('folderPickerList');
    const pathEl = document.getElementById('folderPickerPath');
    listEl.innerHTML = `<div class="muted" style="padding:8px;">Loading…</div>`;
    pathEl.textContent = dir;
    try {
      const res = await fetch('/api/list?dir=' + encodeURIComponent(dir));
      const data = await res.json();
      const dirs = (data.entries || []).filter(e => e.isdir);
      _folderPickerDir = dir;
      if (!dirs.length) {
        listEl.innerHTML = `<div class="muted" style="padding:8px;">No subfolders here</div>`;
        return;
      }
      listEl.innerHTML = dirs.map(d => `
        <div class="folder-picker-item" style="padding:8px; cursor:pointer; border-radius:6px;" onclick="folderPickerLoad('${(dir === '/' ? '' : dir) + '/' + escapeTaskHtml(d.name).replace(/'/g,"\\'")}')">
          📁 ${escapeTaskHtml(d.name)}
        </div>
      `).join('');
    } catch (e) {
      listEl.innerHTML = `<div class="muted" style="padding:8px;">Failed to load folders</div>`;
    }
  }

  function folderPickerGoUp() {
    if (!_folderPickerDir || _folderPickerDir === '/') return;
    const parts = _folderPickerDir.split('/').filter(Boolean);
    parts.pop();
    const parent = '/' + parts.join('/');
    folderPickerLoad(parent === '' ? '/' : parent);
  }

  function folderPickerSelectCurrent() {
    if (window._folderPickerTarget === 'guest') {
      const relG = (_folderPickerDir || '/').replace(/^\/+/, '');
      if (!relG) { alert(t('guest_pick_subfolder')); return; }
      if (typeof window.guestFolderPicked === 'function') window.guestFolderPicked(relG);
      closeFolderPicker();
      return;
    }
    // Store as a mount-relative path with no leading slash (matches what
    // the server expects/normalizes for root_folders); empty/'/' is not
    // added as a real restriction (it would mean "the whole drive").
    const rel = (_folderPickerDir || '/').replace(/^\/+/, '');
    if (!window._editRootFolders) window._editRootFolders = [];
    if (rel && !window._editRootFolders.includes(rel)) {
      window._editRootFolders.push(rel);
      renderEditRootFolders();
    }
    closeFolderPicker();
  }

  function removeEditRootFolder(idx) {
    if (window._editRootFolders && window._editRootFolders.length > idx) {
      window._editRootFolders.splice(idx, 1);
      renderEditRootFolders();
    }
  }

  function renderEditRootFolders() {
    const listEl = document.getElementById('clientEditRootFoldersList');
    const emptyEl = document.getElementById('clientEditRootFoldersEmpty');
    const folders = window._editRootFolders || [];
    if (!folders.length) {
      listEl.innerHTML = `<div class="muted small" id="clientEditRootFoldersEmpty" data-i18n="restricted_folder_none">${t('restricted_folder_none')}</div>`;
      return;
    }
    listEl.innerHTML = folders.map((f, idx) => `
      <div style="display:flex; align-items:center; gap:8px; padding:4px 8px; border:1px solid var(--border-light); border-radius:6px;">
        <span style="flex:1; word-break:break-all;">📁 ${escapeTaskHtml(f)}</span>
        <button class="btn btn-sm" style="color:red; border-color:red;" onclick="removeEditRootFolder(${idx})">✕</button>
      </div>
    `).join('');
  }

  function editClient(clientId) {
    editingClientId = clientId;
    // Fetch client details
    fetch('/api/client_auth/' + encodeURIComponent(clientId))
      .then(res => res.json())
      .then(data => {
        if (!data.ok) { alert('Failed to load client'); return; }
        const c = data.client;
        document.getElementById('clientEditTitle').textContent = 'Edit Client';
        document.getElementById('clientEditUsername').value = c.username || '';
        // Show the client's current password here too (same field as username display above)
        document.getElementById('clientEditPassword').value = '';
        // Restricted folders (empty list = full USB access). Back-compat:
        // older clients may only carry the single "root_folder" field.
        window._editRootFolders = (c.root_folders && c.root_folders.length) ? c.root_folders.slice() : (c.root_folder ? [c.root_folder] : []);
        renderEditRootFolders();
        renderQuotaEditor(data.device, c.quota);
        // Permissions
        const perms = c.permissions || {};
        ['upload','download','rename','delete','mkdir','multiselect','search','show_files_when_download_disabled','call'].forEach(p => {
          const key = 'allow_' + p;
          const id = 'edit_allow_' + p;
          const el = document.getElementById(id);
          if (el) el.checked = perms[key] !== undefined ? perms[key] : true;
        });
        document.getElementById('clientEditModal').style.display = 'flex';
      })
      .catch(e => { alert('Failed to load client'); });
  }

  function closeClientEdit() {
    document.getElementById('clientEditModal').style.display = 'none';
    editingClientId = null;
    window._editTasks = [];
    window._editRootFolders = [];
  }

  async function saveClientEdit() {
    const username = document.getElementById('clientEditUsername').value.trim();
    const password = document.getElementById('clientEditPassword').value;
    if (!username) { alert('Username is required'); return; }
    // Build permissions
    const permissions = {};
    ['upload','download','rename','delete','mkdir','multiselect','search','show_files_when_download_disabled','call'].forEach(p => {
      const key = 'allow_' + p;
      const id = 'edit_allow_' + p;
      const el = document.getElementById(id);
      permissions[key] = el ? el.checked : true;
    });
    // Restricted folders (empty list = full USB access, the default)
    const root_folders = window._editRootFolders || [];
    const payload = {
      username,
      password: password || undefined, // if empty, keep existing (server will ignore)
      permissions,
      root_folders
    };
    // Upload space: only sent when the admin touched the field
    if (window._quotaDirty) {
      const raw = document.getElementById('clientQuotaValue').value.trim();
      let mb = 0;
      if (raw !== '') {
        const v = parseFloat(raw);
        if (isNaN(v) || v < 0) { alert('Invalid quota value'); return; }
        mb = document.getElementById('clientQuotaUnit').value === 'GB' ? v * 1024 : v;
      }
      if (mb > 0 && mb < 100) { alert(t('quota_min')); return; }
      payload.quota_mb = mb;
    }
    const method = editingClientId ? 'PUT' : 'POST';
    const url = editingClientId ? ('/api/client_auth/' + encodeURIComponent(editingClientId)) : '/api/client_auth';
    try {
      const res = await fetch(url, {
        method,
        headers: { 'Content-Type': 'application/json' },
        body: JSON.stringify(payload)
      });
      const data = await res.json();
      if (data.ok) {
        const wasEditing = editingClientId;
        closeClientEdit();
        loadClientsList();
        alert((wasEditing ? 'Client updated' : 'Client created') + (data.warning ? '\n' + data.warning : ''));
      } else {
        alert(data.msg || 'Save failed');
      }
    } catch(e) {
      alert('Save failed');
    }
  }

  async function deleteClient(clientId) {
    if (!confirm('Delete this client?')) return;
    try {
      const res = await fetch('/api/client_auth/' + encodeURIComponent(clientId), { method: 'DELETE' });
      const data = await res.json();
      if (data.ok) {
        loadClientsList();
      } else {
        alert(data.msg || 'Delete failed');
      }
    } catch(e) {
      alert('Delete failed');
    }
  }

  // ==================== DOCUMENT READY ====================
  document.addEventListener('DOMContentLoaded', async ()=>{
    applyTheme(currentTheme);
    applyLanguage(currentLang);
    applyQuickGuideState();
    await fetchSettings();
    loadList(pathFromHash());
    loadMyTasks();
    tmInit();
    updateClientLoginUI();

    // Mandatory Login Page: show the main Logout button only for an
    // authenticated Admin/Device session, and wire it to fully clear the
    // session and send the user back to the Login Page.
    if (window.SERVER_IS_ADMIN) {
      const logoutBtn = document.getElementById('mainLogoutBtn');
      logoutBtn.style.display = '';
      logoutBtn.addEventListener('click', async ()=>{
        try { await fetch('/logout'); } catch(e) {}
        window.location.href = '/';
      });
    }

    // Settings access is Admin-only: a Client session never sees (or can
    // click) the Settings button at all.
    if (window.SERVER_IS_CLIENT) {
      const settingsIconEl = document.getElementById('settingsIcon');
      settingsIconEl.style.display = 'none';
      settingsIconEl.style.pointerEvents = 'none';
    }

    // Show the currently logged-in Client's username at the top of the page.
    if (window.SERVER_IS_CLIENT && window.CLIENT_USERNAME) {
      const badge = document.getElementById('currentUserBadge');
      badge.textContent = t('logged_in_as') + ': ' + window.CLIENT_USERNAME;
      badge.style.display = '';
    }

    // ----- Tab switching for settings modal -----
    document.querySelectorAll('.tab-btn').forEach(btn => {
      btn.addEventListener('click', function() {
        // Remove active class from all tabs
        document.querySelectorAll('.tab-btn').forEach(b => b.classList.remove('active'));
        this.classList.add('active');
        // Hide all tab contents
        document.querySelectorAll('.tab-content').forEach(c => c.style.display = 'none');
        // Show the selected tab content
        const target = document.getElementById(this.dataset.tab);
        if (target) target.style.display = 'block';
        // If Clients tab, load list
        if (this.dataset.tab === 'tabClients') {
          loadClientsList();
        }
      });
    });

    // Event: network mode select change
    document.getElementById('networkModeSelect').addEventListener('change', function() {
      toggleNetworkConfig(this.value === 'wifi');
    });

    // Event: scan wifi button
    document.getElementById('scanWifiBtn').addEventListener('click', scanWifi);

    // Toggle wifi password visibility
    document.querySelector('.toggleWifiPass')?.addEventListener('click', function() {
      const input = this.previousElementSibling;
      if (input) input.type = input.type === 'password' ? 'text' : 'password';
    });

    document.getElementById('refreshBtn').addEventListener('click', ()=>loadList(currentPath));
    document.getElementById('backBtn').addEventListener('click', ()=>{
      if(currentPath === '/') return;
      const parts = currentPath.split('/').filter(p=>p.length>0);
      loadList(parts.length <= 1 ? '/' : '/' + parts.slice(0, -1).join('/'));
    });

    document.getElementById('mkdirBtn').addEventListener('click', async ()=>{
      if(!CURRENT_SETTINGS.allow_mkdir) return alert(t('mkdir_disabled'));
      const name = document.getElementById('newFolderName').value.trim();
      if(!name) return alert(t('fill_folder_name'));
      const foldername = window.mountPath(currentPath, name);
      const res = await window.csrfPost('/mkdir', {foldername});
      if(res.ok) {
        document.getElementById('newFolderName').value = '';
        loadList(currentPath);
      } else alert(t('failed_create_folder'));
    });

    // Checks whether `filename` already exists in `dir` on the currently
    // mounted USB, used to warn the user before an upload silently overwrites
    // an existing file.
    async function checkFileExists(dir, filename){
      try {
        const dirParam = dir === '/' ? '' : ('&dir=' + esc(dir));
        const res = await fetch(`/api/check_exists?filename=${esc(filename)}${dirParam}`);
        if(!res.ok) return false;
        const j = await res.json();
        return !!j.exists;
      } catch(e){
        return false;
      }
    }

    // Builds a "name (1).ext", "name (2).ext", ... variant of `filename` that
    // does not currently exist in `dir`, used for the "Keep Both" choice.
    async function getUniqueName(dir, filename){
      const dotIdx = filename.lastIndexOf('.');
      const base = dotIdx > 0 ? filename.slice(0, dotIdx) : filename;
      const ext = dotIdx > 0 ? filename.slice(dotIdx) : '';
      let candidate = filename;
      let i = 1;
      while(await checkFileExists(dir, candidate) && i <= 1000){
        candidate = `${base} (${i})${ext}`;
        i++;
      }
      return candidate;
    }

    // Chunked upload: every HTTP request carries at most CHUNK_SIZE bytes of
    // file data (files smaller than that still go up in a single request),
    // so uploads of any size keep working through Cloudflare Tunnel's
    // 100MB-per-request limit. 32 MiB reduces request overhead while remaining
    // comfortably below that limit. The next chunk is only sent once the
    // previous one has succeeded; any failed chunk stops the upload and tells
    // the server to delete its ".upload" temp file.
    const CHUNK_SIZE = 16 * 1024 * 1024; 

    // Tracks the upload currently in flight so the Cancel button can abort
    // it: { uploadId, xhr, cancelled }. Also a batch-level flag so Cancel
    // stops the whole multi-file queue, not just the current file.
    let activeUploadController = null;
    let uploadBatchCancelled = false;
    const CANCELLED = 'CANCELLED';

    function sendChunk(url, blob, onProgress, controller){
      return new Promise((resolve, reject) => {
        if(controller && controller.cancelled){ reject(CANCELLED); return; }
        const xhr = new XMLHttpRequest();
        if(controller) controller.xhr = xhr;
        xhr.open('POST', url, true);
        xhr.upload.onprogress = e => {
          if(e.lengthComputable && onProgress) onProgress(e.loaded);
        };
        xhr.onload = () => {
          let body = null;
          try { body = JSON.parse(xhr.responseText); } catch(e) {}
          if(xhr.status === 200 && body && body.ok){
            resolve(body);
          } else {
            reject((body && body.msg) || xhr.responseText || t('upload_failed'));
          }
        };
        xhr.onerror = () => reject(t('upload_failed'));
        xhr.onabort = () => reject(CANCELLED);
        xhr.send(blob);
      });
    }

    function cancelUpload(uploadId){
      if(!uploadId) return;
      try {
        // Fire-and-forget: tell the server to delete the .upload temp file.
        navigator.sendBeacon
          ? navigator.sendBeacon('/upload/cancel', new Blob([JSON.stringify({upload_id: uploadId})], {type:'application/json'}))
          : fetch('/upload/cancel', {method:'POST', headers:{'Content-Type':'application/json'}, body: JSON.stringify({upload_id: uploadId}), keepalive:true});
      } catch(e) {}
    }

    // Shared uploader: used by the Upload button AND by drag-and-drop.
    async function uploadFileList(files){
      if(!CURRENT_SETTINGS.allow_upload) return alert(t('upload_disabled'));
      if(!files || !files.length) return alert(t('select_files'));
      if (window.CLIENT_QUOTA && window.CLIENT_QUOTA.enforced) {
        const q = window.CLIENT_QUOTA;
        if (!q.active) return alert(t('quota_blocked_msg'));
        let need = 0;
        for (const f of files) need += f.size;
        if (need > q.remaining_bytes) return alert(t('quota_exceeds_msg') + ` (${fmtBytes(need)} > ${fmtBytes(q.remaining_bytes)})`);
      }

      const dirParam = currentPath === '/' ? '' : ('&dir=' + esc(currentPath));
      const barEl = document.getElementById('uploadProgress');
      const statusEl = document.getElementById('uploadStatus');
      const cancelBtn = document.getElementById('cancelUploadBtn');
      uploadBatchCancelled = false;

      async function uploadFile(file, targetName) {
        const totalSize = file.size;
        const totalChunks = Math.max(1, Math.ceil(totalSize / CHUNK_SIZE));
        const uploadId = (self.crypto && crypto.randomUUID) ? crypto.randomUUID()
          : `${Date.now()}-${Math.random().toString(16).slice(2)}`;
        let uploadedBytes = 0;

        const updateProgress = (chunkLoaded) => {
          // Progress is based on total bytes uploaded across ALL chunks,
          // not on the number of chunk requests sent.
          const loaded = Math.min(totalSize, uploadedBytes + chunkLoaded);
          const pct = totalSize > 0 ? (loaded / totalSize) * 100 : 100;
          barEl.style.width = pct.toFixed(1) + '%';
          statusEl.textContent = `Uploading ${targetName}: ${pct.toFixed(1)}%`;
        };

        activeUploadController = { uploadId, xhr: null, cancelled: false };
        cancelBtn.style.display = 'inline-block';

        try {
          for(let chunkIndex = 0; chunkIndex < totalChunks; chunkIndex++){
            if(uploadBatchCancelled || activeUploadController.cancelled) throw CANCELLED;
            const start = chunkIndex * CHUNK_SIZE;
            const end = Math.min(start + CHUNK_SIZE, totalSize);
            const blob = file.slice(start, end);
            const url = `/upload/chunk?upload_id=${encodeURIComponent(uploadId)}`
              + `&filename=${esc(targetName)}${dirParam}`
              + `&total_size=${totalSize}&chunk_index=${chunkIndex}&total_chunks=${totalChunks}&chunk_size=${CHUNK_SIZE}`;
            // Send this chunk; only move on to the next one after it succeeds.
            await sendChunk(url, blob, (chunkLoaded) => updateProgress(chunkLoaded), activeUploadController);
            uploadedBytes += (end - start);
            updateProgress(0);
          }
          if(uploadBatchCancelled || activeUploadController.cancelled) throw CANCELLED;
          await sendChunk(
            `/upload/complete`,
            new Blob([JSON.stringify({upload_id: uploadId, filename: targetName, dir: currentPath, total_size: totalSize})], {type:'application/json'}),
            null,
            activeUploadController
          );
        } catch(err){
          // Whether it failed or was cancelled, make sure the server drops
          // the partial ".upload" temp file - the incomplete upload must
          // never be left behind under any filename.
          cancelUpload(uploadId);
          throw err;
        } finally {
          activeUploadController = null;
        }
      }

      let uploadedCount = 0;
      let failedCount = 0;
      let wasCancelled = false;

      for(let file of files){
        if(uploadBatchCancelled) break;
        let targetName = file.name;
        try {
          const exists = await checkFileExists(currentPath, file.name);
          if(exists){
            const choice = await askUploadConflict(file.name);
            if(choice === 'cancel') continue;
            if(choice === 'keep'){
              targetName = await getUniqueName(currentPath, file.name);
            }
          }
          await uploadFile(file, targetName);
          uploadedCount++;
        } catch(err){
          if(err === CANCELLED){
            wasCancelled = true;
            break;
          }
          failedCount++;
          alert(t('upload_failed').replace('%s', file.name) + ((typeof err === 'string' && err) ? '\n' + err.slice(0, 300) : ''));
        }
      }
      cancelBtn.style.display = 'none';
      barEl.style.width = '0%';
      // نمایش پیام نهایی
      if (wasCancelled) {
        statusEl.textContent = '⛔ Upload cancelled.';
        setTimeout(() => { statusEl.textContent = ''; }, 4000);
      } else if (uploadedCount > 0 || failedCount > 0) {
        let msg = '';
        if (uploadedCount > 0 && failedCount === 0) {
          msg = `✅ ${uploadedCount} file(s) uploaded successfully.`;
        } else if (uploadedCount > 0 && failedCount > 0) {
          msg = `⚠️ ${uploadedCount} file(s) uploaded, ${failedCount} failed.`;
        } else {
          msg = `❌ All ${failedCount} file(s) failed to upload.`;
        }
        statusEl.textContent = msg;
        // پاک کردن پیام بعد از ۴ ثانیه
        setTimeout(() => {
          statusEl.textContent = '';
        }, 4000);
      } else {
        statusEl.textContent = '';
      }
      loadList(currentPath);
    }

    document.getElementById('uploadBtn').addEventListener('click', async ()=>{
      const files = document.getElementById('fileInput').files;
      await uploadFileList(files);
      document.getElementById('fileInput').value = '';
    });

    // Cancel button: stops the in-flight chunk request immediately, tells
    // the rest of the batch loop to stop moving on to further files, and
    // asks the server to delete the current ".upload" temp file so no
    // incomplete upload is ever left behind.
    document.getElementById('cancelUploadBtn').addEventListener('click', () => {
      uploadBatchCancelled = true;
      if(activeUploadController){
        activeUploadController.cancelled = true;
        if(activeUploadController.xhr){
          try { activeUploadController.xhr.abort(); } catch(e) {}
        }
      }
    });

    // Drag-and-drop upload (desktop browser): dropping files anywhere on the
    // upload card sends them straight to uploadFileList, same as the button.
    (function initDragAndDrop(){
      const dropTarget = document.getElementById('uploadCard');
      if(!dropTarget) return;
      let dragCounter = 0;

      function isFileDrag(e){
        return e.dataTransfer && Array.from(e.dataTransfer.types || []).includes('Files');
      }

      dropTarget.addEventListener('dragenter', (e)=>{
        if(!isFileDrag(e)) return;
        e.preventDefault();
        dragCounter++;
        dropTarget.classList.add('dragover');
      });

      dropTarget.addEventListener('dragover', (e)=>{
        if(!isFileDrag(e)) return;
        e.preventDefault();
        if(e.dataTransfer) e.dataTransfer.dropEffect = 'copy';
      });

      dropTarget.addEventListener('dragleave', (e)=>{
        if(!isFileDrag(e)) return;
        dragCounter = Math.max(0, dragCounter - 1);
        if(dragCounter === 0) dropTarget.classList.remove('dragover');
      });

      dropTarget.addEventListener('drop', async (e)=>{
        if(!isFileDrag(e)) return;
        e.preventDefault();
        dragCounter = 0;
        dropTarget.classList.remove('dragover');
        const files = e.dataTransfer.files;
        await uploadFileList(files);
      });

      // Prevent the browser from navigating away if a file is dropped
      // outside the dropzone but still inside the page.
      ['dragover','drop'].forEach(evt=>{
        window.addEventListener(evt, (e)=>{
          if(isFileDrag(e)) e.preventDefault();
        });
      });
    })();

    // Multi-select events
    document.getElementById('selectAllCheckbox').addEventListener('change', (e) => {
        const checkboxes = document.querySelectorAll('.item-checkbox');
        if (e.target.checked) {
            checkboxes.forEach(cb => {
                cb.checked = true;
                selectedItems.add(cb.dataset.name);
            });
        } else {
            checkboxes.forEach(cb => { cb.checked = false; });
            selectedItems.clear();
        }
        updateCheckboxes();
    });

    document.getElementById('selectAllBtn').addEventListener('click', () => {
        document.querySelectorAll('.item-checkbox').forEach(cb => {
            cb.checked = true;
            selectedItems.add(cb.dataset.name);
        });
        updateCheckboxes();
    });

    document.getElementById('deselectAllBtn').addEventListener('click', () => {
        document.querySelectorAll('.item-checkbox').forEach(cb => { cb.checked = false; });
        selectedItems.clear();
        updateCheckboxes();
    });

    document.getElementById('multiDeleteBtn').addEventListener('click', async () => {
        if (!CURRENT_SETTINGS.allow_delete) return alert(t('delete_disabled'));
        if (selectedItems.size === 0) return alert(t('no_items_selected'));
        if (!confirm(t('delete_selected_confirm').replace('%s', selectedItems.size))) return;
        
        const items = Array.from(selectedItems);
        let successCount = 0;
        let failCount = 0;
        for (const item of items) {
            try {
                const filename = decodeURIComponent(item);
                const res = await window.csrfPost('/delete', {
                    name: window.mountPath(currentPath, filename)
                });
                if (res.ok) successCount++;
                else failCount++;
            } catch (e) { failCount++; }
        }
        alert(`Deleted: ${successCount} items, Failed: ${failCount} items`);
        selectedItems.clear();
        loadList(currentPath);
    });

    document.getElementById('multiDownloadBtn').addEventListener('click', async () => {
        if (!CURRENT_SETTINGS.allow_download) return alert(t('download_disabled'));
        if (selectedItems.size === 0) return alert(t('no_items_selected'));
        
        if (selectedItems.size === 1) {
            const item = Array.from(selectedItems)[0];
            const decodedItem = decodeURIComponent(item);
            const entry = currentEntries.find(e => e.name === decodedItem);
            if (entry && !entry.isdir) {
                window.location.href = '/download?file=' + esc((currentPath === '/' ? '/' + decodedItem : currentPath + '/' + decodedItem)) + '&client_ts=' + Date.now();
            } else {
                alert('Cannot download folders individually. Use multi-download for folders.');
            }
            return;
        }
        
        const items = Array.from(selectedItems).map(item => decodeURIComponent(item));
        try {
            const res = await fetch('/api/multi_download', {
                method: 'POST',
                headers: { 'Content-Type': 'application/json' },
                body: JSON.stringify({ items: items, path: currentPath })
            });
            if (!res.ok) {
                const error = await res.json();
                alert(t('download_disabled') + ': ' + (error.msg || ''));
                return;
            }
            const blob = await res.blob();
            const url = window.URL.createObjectURL(blob);
            const a = document.createElement('a');
            a.href = url;
            a.download = 'selected_files.zip';
            document.body.appendChild(a);
            a.click();
            window.URL.revokeObjectURL(url);
            document.body.removeChild(a);
        } catch (e) {
            alert(t('download_disabled') + ': ' + e.message);
        }
    });

    // Settings modal handlers
    document.getElementById('settingsIcon').addEventListener('click', ()=>{
      // The Admin/Device session that logged into the main page is already
      // authenticated — no separate "Settings password" is required
      // anymore. Go straight to the Settings panel, pre-filled with the
      // data already loaded by fetchSettings() at page load.
      if (window.SERVER_IS_ADMIN) {
        document.getElementById('newAdminUser').value = CURRENT_SETTINGS.admin_user || '';
        // SECURITY: the password is never sent back by the server (only
        // its hash is stored), so this field always starts empty; a new
        // password must be typed in explicitly to save changes.
        document.getElementById('newAdminPass').value = '';
        document.getElementById('hotspot_ssid').value = CURRENT_SETTINGS.hotspot_ssid || '';
        document.getElementById('hotspot_psk').value = CURRENT_SETTINGS.hotspot_psk || '';
        document.getElementById('networkModeSelect').value = CURRENT_SETTINGS.network_mode || 'hotspot';
        document.getElementById('wifi_ssid').value = CURRENT_SETTINGS.wifi_ssid || '';
        document.getElementById('wifi_psk').value = CURRENT_SETTINGS.wifi_psk || '';
        toggleNetworkConfig(CURRENT_SETTINGS.network_mode === 'wifi');
        refreshNetworkStatus();
        document.getElementById('loginSection').style.display = 'none';
        document.getElementById('settingsSection').style.display = 'block';
        document.getElementById('settingsModal').style.display = 'flex';
        return;
      }
      // Fallback (should not normally be reachable: the Settings button is
      // hidden entirely for Client sessions, and Settings requires the
      // Admin/Device login).
      document.getElementById('loginSection').style.display = 'block';
      document.getElementById('settingsSection').style.display = 'none';
      document.getElementById('settingsModal').style.display = 'flex';
    });

    document.getElementById('loginBtn').addEventListener('click', async ()=>{
      const user = document.getElementById('loginUser').value;
      const pass = document.getElementById('loginPass').value;
      try {
        const res = await fetch('/login', {
          method:'POST',
          headers:{'Content-Type':'application/x-www-form-urlencoded'},
          body:`username=${encodeURIComponent(user)}&password=${encodeURIComponent(pass)}`
        });
        if(res.ok){
          document.getElementById('loginSection').style.display = 'none';
          document.getElementById('settingsSection').style.display = 'block';
          const settings = await fetch('/api/settings').then(r=>r.json()).catch(()=>CURRENT_SETTINGS);
          document.getElementById('newAdminUser').value = settings.admin_user || '';
          // SECURITY: the password is never sent back by the server (only
          // its hash is stored), so this field always starts empty; a new
          // password must be typed in explicitly to save changes.
          document.getElementById('newAdminPass').value = '';
          document.getElementById('hotspot_ssid').value = settings.hotspot_ssid || '';
          document.getElementById('hotspot_psk').value = settings.hotspot_psk || '';
          // Load network settings
          document.getElementById('networkModeSelect').value = settings.network_mode || 'hotspot';
          document.getElementById('wifi_ssid').value = settings.wifi_ssid || '';
          document.getElementById('wifi_psk').value = settings.wifi_psk || '';
          toggleNetworkConfig(settings.network_mode === 'wifi');
          refreshNetworkStatus();
        } else alert(t('invalid_credentials'));
      } catch(e){ alert(t('login_failed')); }
    });

    // Password toggles
    ['togglePass', 'toggleNewAdminPass', 'toggleHotspotPass', 'togglewifiPass', 'toggleClientPass', 'toggleEditPass'].forEach(id => {
      const toggle = document.getElementById(id);
      if(toggle){
        toggle.addEventListener('click', function(){
          const input = this.previousElementSibling;
          if(input) input.type = input.type === 'password' ? 'text' : 'password';
        });
      }
    });

    // ---- Save Access settings only (no network) ----
    document.getElementById('saveSettingsBtn').addEventListener('click', async ()=>{
      const payload = {
        allow_upload: document.getElementById('opt_upload').checked,
        allow_download: document.getElementById('opt_download').checked,
        allow_rename: document.getElementById('opt_rename').checked,
        allow_delete: document.getElementById('opt_delete').checked,
        allow_mkdir: document.getElementById('opt_mkdir').checked,
        allow_multiselect: document.getElementById('opt_multiselect').checked,
        allow_search: document.getElementById('opt_search').checked,
        allow_show_files_when_download_disabled: document.getElementById('opt_show_files_when_disabled').checked,
        allow_client_calls: document.getElementById('opt_client_calls').checked
      };
      try {
        const res = await fetch('/api/settings/file', {
          method: 'POST',
          headers: {'Content-Type':'application/json'},
          body: JSON.stringify(payload)
        });
        if (!res.ok) {
          alert(t('save_failed'));
          return;
        }
        alert('Access settings saved successfully.');
        // Reload to apply changes (optional)
        location.reload();
      } catch(e){ alert(t('save_failed')); }
    });

    // ---- Save Network settings only (separate button) ----
    document.getElementById('saveNetworkBtn').addEventListener('click', async ()=>{
      const saved = await saveNetworkSettings();
      if (saved) {
        alert('Network settings saved and applied successfully.');
        // Optionally reload to reflect new IP/status
        // location.reload();
      }
    });

    document.getElementById('saveLoginBtn').addEventListener('click', async ()=>{
      const newUser = document.getElementById('newAdminUser').value.trim();
      const newPass = document.getElementById('newAdminPass').value;
      if(!newUser) return alert(t('username_required') || 'Username cannot be empty');
      if(!newPass) return alert(t('password_required') || 'Password cannot be empty');
      if(newPass.length < 8) return alert(t('password_length'));
      const payload = { admin_user: newUser, admin_pass: newPass };
      try {
        const res = await fetch('/api/settings/admin', {
          method:'POST',
          headers:{'Content-Type':'application/json'},
          body: JSON.stringify(payload)
        });
        const data = await res.json().catch(()=>({}));
        if(res.ok && data.ok){
          closeLoginSettings();
          alert(t('admin_saved'));
          // SECURITY: the credentials just changed, so the current session
          // was invalidated server-side. Send everyone back to the
          // mandatory Login Page to sign in again with the new password.
          window.location.href = '/';
        } else {
          alert(data.msg || t('save_failed'));
        }
      } catch(e){ alert(t('save_failed')); }
    });

    document.getElementById('saveHotspotBtn').addEventListener('click', async ()=>{
      const ssid = document.getElementById('hotspot_ssid').value.trim();
      const psk = document.getElementById('hotspot_psk').value;
      if(!ssid) return alert(t('ssid_required'));
      if(psk && psk.length < 8) return alert(t('password_length'));
      
      try {
        const res = await fetch('/api/settings/hotspot', {
          method:'POST',
          headers:{'Content-Type':'application/json'},
          body: JSON.stringify({hotspot_ssid:ssid, hotspot_psk:psk})
        });
        if(res.ok){
          closeHotspotSettings();
          alert(t('hotspot_saved'));
          // Update display
          document.getElementById('currentHotspotSSID').textContent = ssid;
          document.getElementById('currentHotspotPSK').textContent = psk ? '••••••••' : '-';
        } else alert(t('save_failed'));
      } catch(e){ alert(t('save_failed')); }
    });

    document.getElementById('btnLoginSettings').addEventListener('click', ()=>{
      document.getElementById('loginSettingsModal').style.display = 'flex';
    });
    document.getElementById('btnHotspotSettings').addEventListener('click', ()=>{
      document.getElementById('hotspotSettingsModal').style.display = 'flex';
    });
    document.getElementById('btnCheckUpdate').addEventListener('click', ()=>{
      document.getElementById('updateModal').style.display = 'flex';
    });

    document.getElementById('doCheckUpdateBtn').addEventListener('click', async ()=>{
      const ssid = document.getElementById('update_ssid').value;
      const psk = document.getElementById('update_psk').value;
      try {
        const res = await fetch('/api/check_update', {
          method:'POST',
          headers:{'Content-Type':'application/json'},
          body: JSON.stringify({ssid, psk})
        });
        const j = await res.json();
        if (j.ok && j.updated === false) { alert(t('update_uptodate')); closeUpdateModal(); return; }
        alert(j.ok ? t('update_success') : t('update_failed').replace('%s', j.msg || ''));
        if(j.ok) closeUpdateModal();
      } catch(e){ alert(t('req_failed')); }
    });

    document.getElementById('btnActivityLog').addEventListener('click', ()=>{
      window.open('/activity_log', '_blank');
    });

    document.getElementById('searchBtn').addEventListener('click', doSearch);
    document.getElementById('clearSearchBtn').addEventListener('click', exitSearchMode);
    document.getElementById('searchInput').addEventListener('keydown', (e)=>{
      if(e.key === 'Enter') doSearch();
    });

    // Delete and rename (global)
    window.del = async function(nameEsc){
        if(!CURRENT_SETTINGS.allow_delete) return alert(t('delete_disabled'));
        if(!confirm(t('delete_confirm'))) return;
        const filename = decodeURIComponent(nameEsc);
        const res = await window.csrfPost('/delete', {
            name: window.mountPath(currentPath, filename)
        });
        if(res.ok) {
            if (selectedItems.has(nameEsc)) {
                selectedItems.delete(nameEsc);
                updateCheckboxes();
            }
            loadList(currentPath);
        } else alert(t('delete_failed'));
    };

    window.renameItem = async function(nameEsc){
        if(!CURRENT_SETTINGS.allow_rename) return alert(t('rename_disabled'));
        const oldName = decodeURIComponent(nameEsc);
        const newName = prompt(t('rename_prompt'), oldName);
        if(!newName || !newName.trim()) return;
        const res = await window.csrfPost('/rename', {
            oldname: window.mountPath(currentPath, oldName),
            newname: window.mountPath(currentPath, newName.trim())
        });
        if(res.ok) {
            if (selectedItems.has(nameEsc)) {
                selectedItems.delete(nameEsc);
                updateCheckboxes();
            }
            loadList(currentPath);
        } else alert(t('rename_failed'));
    };

    window.addEventListener('hashchange', ()=> loadList(pathFromHash()));

    // ----- Clients tab: add client button -----
    document.getElementById('addClientBtn').addEventListener('click', openAddClient);
    // Client edit modal save
    document.getElementById('clientEditSaveBtn').addEventListener('click', saveClientEdit);
    ['input', 'change'].forEach(ev => {
      document.getElementById('clientQuotaValue').addEventListener(ev, () => { window._quotaDirty = true; });
      document.getElementById('clientQuotaUnit').addEventListener(ev, () => { window._quotaDirty = true; });
    });
    document.getElementById('clientQuotaClearBtn').addEventListener('click', () => {
      document.getElementById('clientQuotaValue').value = '';
      window._quotaDirty = true;
    });
    // Client edit modal: restricted folder picker
    document.getElementById('clientEditBrowseFolderBtn').addEventListener('click', openFolderPicker);
    document.getElementById('clientEditClearFolderBtn').addEventListener('click', () => {
      window._editRootFolders = [];
      renderEditRootFolders();
    });
    document.getElementById('folderPickerUpBtn').addEventListener('click', folderPickerGoUp);
    document.getElementById('folderPickerSelectBtn').addEventListener('click', folderPickerSelectCurrent);
    // Client login
    document.getElementById('clientLoginSubmitBtn').addEventListener('click', performClientLogin);
    document.getElementById('clientLoginPass').addEventListener('keydown', (e) => {
      if (e.key === 'Enter') performClientLogin();
    });
    document.getElementById('clientLoginUser').addEventListener('keydown', (e) => {
      if (e.key === 'Enter') performClientLogin();
    });
  });
</script>
<script>
// ---- Settings > Guest (no-login shared folder) ----
(function(){
  function el(id){ return document.getElementById(id); }
  var guestFolder = '';
  function setSwitch(key, val){
    var i = el('opt_' + key), l = el('switch_' + key);
    if(!i || !l) return;
    i.checked = !!val;
    l.classList.toggle('on', !!val);
  }
  ['guest_enabled','guest_upload','guest_download'].forEach(function(k){
    var i = el('opt_' + k), l = el('switch_' + k);
    if(i && l) i.addEventListener('change', function(){ l.classList.toggle('on', i.checked); });
  });
  function renderFolder(){
    el('guestFolderLabel').textContent = guestFolder ? ('/' + guestFolder) : t('guest_no_folder');
  }
  function fill(){
    var s = (typeof CURRENT_SETTINGS !== 'undefined' && CURRENT_SETTINGS) ? CURRENT_SETTINGS : {};
    setSwitch('guest_enabled', s.guest_enabled);
    setSwitch('guest_upload', s.guest_allow_upload);
    setSwitch('guest_download', s.guest_allow_download);
    guestFolder = s.guest_folder || '';
    renderFolder();
  }
  window.guestFolderPicked = function(rel){ guestFolder = rel; renderFolder(); };
  el('guestBrowseBtn').addEventListener('click', function(){
    window._folderPickerTarget = 'guest';
    el('folderPickerSelectBtn').textContent = t('guest_use_folder');
    openFolderPicker();
  });
  el('guestClearBtn').addEventListener('click', function(){ guestFolder = ''; renderFolder(); });
  el('settingsIcon').addEventListener('click', fill);
  el('guestSaveBtn').addEventListener('click', async function(){
    var payload = {
      guest_enabled: el('opt_guest_enabled').checked,
      guest_folder: guestFolder,
      guest_allow_upload: el('opt_guest_upload').checked,
      guest_allow_download: el('opt_guest_download').checked
    };
    try{
      var res = await fetch('/api/settings/guest', {
        method: 'POST', headers: {'Content-Type': 'application/json'},
        body: JSON.stringify(payload)
      });
      var data = await res.json().catch(function(){ return {}; });
      if(res.ok && data.ok){
        if(typeof CURRENT_SETTINGS !== 'undefined') Object.assign(CURRENT_SETTINGS, data.settings);
        fill();
        alert(t('guest_saved'));
      } else {
        alert(data.msg || t('save_failed'));
      }
    } catch(e){ alert(t('save_failed')); }
  });
  fill();
})();
</script>
</body>
</html>
"""

# -----------------------------
# Standalone, mandatory Login Page.
# This is the ONLY thing shown at "/" until a session exists (Admin OR
# Client). Nothing about the File Manager, Settings, or any other part of
# Byte Box is rendered or reachable before a successful login here.
# -----------------------------
LOGIN_PAGE_HTML = r"""
<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1">
<title>Byte Box &middot; Login</title>
<script>
  (function(){
    try{
      var t = localStorage.getItem('ui-theme');
      if (t === 'dark') document.documentElement.setAttribute('data-theme', 'dark');
    } catch(e){}
  })();
</script>
<style>
  :root{
    --bg: #f8fafc;
    --panel: #ffffff;
    --input-bg: #ffffff;
    --accent: #2563eb;
    --accent-2: #1e40af;
    --muted: #334155;
    --muted-2: #64748b;
    --border-light: #e2e8f0;
    --card-shadow: 0 20px 25px -5px rgba(0,0,0,0.08), 0 10px 10px -5px rgba(0,0,0,0.02);
    --radius: 18px;
    --radius-sm: 12px;
    --danger: #dc2626;
  }
  html[data-theme="dark"]{
    --bg: #0f172a;
    --panel: #1e293b;
    --input-bg: #0f172a;
    --accent: #3b82f6;
    --accent-2: #60a5fa;
    --muted: #e2e8f0;
    --muted-2: #94a3b8;
    --border-light: #334155;
    --card-shadow: 0 20px 25px -5px rgba(0,0,0,0.35), 0 10px 10px -5px rgba(0,0,0,0.2);
  }
  *{ box-sizing:border-box; }
  html,body{
    height:100%; margin:0;
    font-family:'Inter',system-ui,-apple-system,BlinkMacSystemFont,'Segoe UI',Roboto,sans-serif;
    background:var(--bg); color:var(--muted); -webkit-font-smoothing:antialiased;
  }
  body{
    display:flex; align-items:center; justify-content:center;
    min-height:100vh; padding:24px;
  }
  .card{
    width:100%; max-width:400px;
    background:var(--panel); border:1px solid var(--border-light);
    border-radius:var(--radius); box-shadow:var(--card-shadow);
    padding:36px 32px;
  }
  .top-row{ display:flex; justify-content:flex-end; gap:8px; margin-bottom:12px; }
  .icon-btn{
    background:none; border:1px solid var(--border-light); color:var(--muted-2);
    border-radius:10px; padding:6px 10px; font-size:13px; cursor:pointer;
  }
  .icon-btn:hover{ color:var(--accent); border-color:var(--accent); }

  /* ===== Brand + Byte Box animated logo ===== */
  .brand{
    text-align:center;
    margin-bottom:28px;
    position:relative;
    z-index:0; /* keeps the logo's glow inside this stacking context */
  }
  .brand h1{ font-size:16px; font-weight:600; color:var(--muted-2); margin:14px 0 0; }

  .byte-logo{
    width:160px;
    height:72px;
    background:linear-gradient(145deg, #2563eb, #1e40af);
    border-radius:16px;
    display:inline-flex;
    align-items:center;
    justify-content:center;
    color:#fff;
    font-weight:800;
    font-size:26px;
    letter-spacing:0.5px;
    text-transform:uppercase;
    box-shadow:
      0 20px 30px -10px rgba(37, 99, 235, 0.4),
      inset 0 -2px 0 rgba(0,0,0,0.2);
    position:relative;
    transform-style:preserve-3d;
    transition:all 0.4s cubic-bezier(0.175, 0.885, 0.32, 1.275);
    padding:0 12px;
    white-space:nowrap;
    line-height:1;
    animation:naturalPulse 2.2s ease-in-out infinite;
    user-select:none;
  }
  .byte-logo::before{
    content:'';
    position:absolute;
    inset:0;
    border-radius:16px;
    background:linear-gradient(145deg, #3b82f6, #1e40af);
    transform:translateZ(-5px);
    filter:blur(8px);
    opacity:0.5;
    transition:all 0.4s ease;
    z-index:-1;
    animation:glowPulse 2.2s ease-in-out infinite;
  }
  .byte-logo::after{
    content:'';
    position:absolute;
    width:6px;
    height:6px;
    background:rgba(255,255,255,0.3);
    border-radius:50%;
    top:10px;
    right:10px;
    opacity:0.5;
  }
  .byte-logo:hover{
    transform:translateY(-5px) rotate(2deg);
    box-shadow:0 30px 40px -10px rgba(37, 99, 235, 0.6);
    background:linear-gradient(145deg, #1e40af, #2563eb);
    animation:none;
  }
  .byte-logo:hover::before{
    transform:translateZ(-10px);
    filter:blur(12px);
    opacity:0.7;
  }

  @keyframes naturalPulse{
    0%{ transform:scale(1); box-shadow:0 20px 30px -10px rgba(37,99,235,0.4); filter:brightness(1); }
    15%{ transform:scale(1.02); box-shadow:0 25px 35px -8px rgba(37,99,235,0.7); filter:brightness(1.1); }
    30%{ transform:scale(1); box-shadow:0 20px 30px -10px rgba(37,99,235,0.4); filter:brightness(1); }
    45%{ transform:scale(1.01); box-shadow:0 22px 32px -9px rgba(37,99,235,0.55); filter:brightness(1.05); }
    60%{ transform:scale(1); box-shadow:0 20px 30px -10px rgba(37,99,235,0.4); filter:brightness(1); }
    100%{ transform:scale(1); box-shadow:0 20px 30px -10px rgba(37,99,235,0.4); filter:brightness(1); }
  }
  @keyframes glowPulse{
    0%,100%{ opacity:0.5; filter:blur(8px); }
    15%{ opacity:0.8; filter:blur(10px); }
    30%{ opacity:0.5; filter:blur(8px); }
    45%{ opacity:0.65; filter:blur(9px); }
    60%{ opacity:0.5; filter:blur(8px); }
  }

  label{ display:block; font-size:13px; font-weight:600; color:var(--muted-2); margin:16px 0 6px; }
  input[type=text], input[type=password]{
    width:100%; padding:12px 14px; border-radius:var(--radius-sm);
    border:1px solid var(--border-light); background:var(--input-bg);
    color:var(--muted); font-size:15px; outline:none; transition:border-color .15s;
  }
  input[type=text]:focus, input[type=password]:focus{ border-color:var(--accent); }
  .pass-wrap{ position:relative; }
  .pass-wrap .toggle{
    position:absolute; right:12px; top:50%; transform:translateY(-50%);
    cursor:pointer; color:var(--muted-2); user-select:none;
  }
  .btn-primary{
    width:100%; margin-top:24px; padding:13px; border:none; border-radius:var(--radius-sm);
    background:linear-gradient(135deg, var(--accent), var(--accent-2));
    color:#fff; font-size:15px; font-weight:700; cursor:pointer; transition:opacity .15s;
  }
  .btn-primary:hover{ opacity:0.92; }
  .btn-primary:disabled{ opacity:0.6; cursor:not-allowed; }
  .error{
    display:none; margin-top:16px; padding:10px 12px; border-radius:10px;
    background:rgba(220,38,38,0.1); color:var(--danger); font-size:13px; text-align:center;
  }
  .card-footer{
    margin-top:20px;
    padding-top:14px;
    border-top:1px solid rgba(255,255,255,0.08);
    text-align:center;
  }
  .card-footer .footer-copy{
    margin:0;
    font-size:12px;
    color:var(--muted-2);
    opacity:0.85;
    letter-spacing:0.3px;
  }
  .card-footer .footer-copy span{ font-weight:600; }
  .switch-link{ text-align:center; margin-top:20px; font-size:13px; }
  .switch-link a{ color:var(--accent); text-decoration:none; cursor:pointer; }
  .switch-link a:hover{ text-decoration:underline; }
  .hidden{ display:none !important; }
  @media (max-width:480px){
    .card{ padding:28px 20px; }
    .byte-logo{ width:140px; height:64px; font-size:22px; }
  }
</style>
{% if guest_enabled %}
<style>
  .card.wide{ max-width:720px; }
  .login-tabs{ display:flex; gap:6px; margin:0 0 22px; border-bottom:1px solid var(--border-light); }
  .login-tab{
    flex:1; background:none; border:none; padding:10px 8px; font:inherit; font-size:14px;
    font-weight:600; color:var(--muted-2); cursor:pointer;
    border-bottom:2px solid transparent; margin-bottom:-1px;
  }
  .login-tab:hover{ color:var(--accent); }
  .login-tab.active{ color:var(--accent); border-bottom-color:var(--accent); }
  .guest-hidden{ display:none !important; }
  .g-sub{ text-align:center; font-size:13px; color:var(--muted-2); margin:0 0 16px; }
  .g-bar{ display:flex; align-items:center; gap:8px; margin-bottom:12px; }
  .g-path{ flex:1; font-size:13px; color:var(--muted-2); word-break:break-all; direction:ltr; text-align:left; }
  .g-btn{
    background:var(--panel); color:var(--muted); border:1px solid var(--border-light);
    border-radius:10px; padding:7px 12px; font:inherit; font-size:13px; cursor:pointer;
  }
  .g-btn:hover:not(:disabled){ color:var(--accent); border-color:var(--accent); }
  .g-btn:disabled{ opacity:.45; cursor:default; }
  .g-btn.primary{ background:var(--accent); color:#fff; border-color:var(--accent); }
  .g-btn.primary:hover:not(:disabled){ color:#fff; opacity:.92; }
  .g-drop{
    border:2px dashed var(--border-light); border-radius:var(--radius-sm); padding:16px;
    text-align:center; margin-bottom:14px; color:var(--muted-2); font-size:13px;
  }
  .g-drop.over{ border-color:var(--accent); background:rgba(37,99,235,0.06); }
  .g-drop .g-btn{ margin-bottom:6px; }
  .g-list{ border:1px solid var(--border-light); border-radius:var(--radius-sm); max-height:300px; overflow-y:auto; }
  .g-row{
    display:flex; align-items:center; gap:10px; padding:9px 12px;
    border-bottom:1px solid var(--border-light); font-size:14px;
  }
  .g-row:last-child{ border-bottom:0; }
  .g-row.dir{ cursor:pointer; }
  .g-row.dir:hover{ background:rgba(37,99,235,0.06); }
  .g-name{ flex:1; word-break:break-all; }
  .g-size{ font-size:12px; color:var(--muted-2); white-space:nowrap; }
  .g-row a{ color:var(--accent); text-decoration:none; font-size:13px; white-space:nowrap; }
  .g-row a:hover{ text-decoration:underline; }
  .g-note{ padding:14px; text-align:center; font-size:13px; color:var(--muted-2); }
  .g-up{ margin-bottom:14px; }
  .g-up-item{ padding:8px 0; font-size:13px; border-bottom:1px solid var(--border-light); }
  .g-up-item:last-child{ border-bottom:0; }
  .g-up-top{ display:flex; justify-content:space-between; gap:8px; margin-bottom:5px; }
  .g-up-name{ word-break:break-all; }
  .g-up-state{ color:var(--muted-2); white-space:nowrap; }
  .g-up-state.err{ color:var(--danger); }
  .g-prog{ height:6px; background:var(--border-light); border-radius:6px; overflow:hidden; }
  .g-prog > div{ height:100%; width:0; background:var(--accent); transition:width .15s; }
</style>
{% endif %}
</head>
<body>
  <div class="card">
    <div class="top-row">
      <button class="icon-btn" id="langToggle" type="button">FA</button>
      <button class="icon-btn" id="themeToggle" type="button">🌙</button>
    </div>
    <div class="brand">
      <div class="byte-logo">Byte Box</div>
      <h1 id="pageSubtitle">Sign in to continue</h1>
    </div>
{% if guest_enabled %}
    <div class="login-tabs" id="loginTabs">
      <button type="button" class="login-tab active" id="tabLoginBtn">Login</button>
      <button type="button" class="login-tab" id="tabGuestBtn">Guest Files</button>
    </div>
{% endif %}

    <form id="adminForm" autocomplete="off">
      <label id="lblUser" for="username">Username</label>
      <input type="text" id="username" name="username" autocomplete="username" required>

      <label id="lblPass" for="password">Password</label>
      <div class="pass-wrap">
        <input type="password" id="password" name="password" autocomplete="current-password" required>
        <span class="toggle" id="togglePass">👁️</span>
      </div>

      <button type="submit" class="btn-primary" id="submitBtn">Login</button>
      <div class="error" id="errorBox"></div>
    </form>

    <form id="clientForm" class="hidden" autocomplete="off">
      <label id="lblClientUser" for="clientUsername">Username</label>
      <input type="text" id="clientUsername" name="clientUsername" autocomplete="username" required>

      <label id="lblClientPass" for="clientPassword">Password</label>
      <div class="pass-wrap">
        <input type="password" id="clientPassword" name="clientPassword" autocomplete="current-password" required>
        <span class="toggle" id="toggleClientPass">👁️</span>
      </div>

      <button type="submit" class="btn-primary" id="clientSubmitBtn">Login</button>
      <div class="error" id="clientErrorBox"></div>
    </form>

    <div class="switch-link">
      <a id="showClientLogin">Login as Client instead</a>
      <a id="showAdminLogin" class="hidden">Back to Admin Login</a>
    </div>
{% if guest_enabled %}
    <div id="guestPanel" class="guest-hidden">
      <p class="g-sub" id="gSub"></p>
      <div id="gUploadBox" class="guest-hidden">
        <div class="g-drop" id="gDrop">
          <button type="button" class="g-btn primary" id="gPickBtn"></button>
          <div id="gDropHint"></div>
          <input type="file" id="gFileInput" multiple class="guest-hidden">
        </div>
        <div class="g-up" id="gUploads"></div>
      </div>
      <div id="gFilesBox">
        <div class="g-bar">
          <button type="button" class="g-btn" id="gUpBtn"></button>
          <div class="g-path" id="gPath">/</div>
          <button type="button" class="g-btn" id="gRefreshBtn"></button>
        </div>
        <div class="g-list" id="gList"></div>
      </div>
      <div class="g-note" id="gMsg"></div>
    </div>
{% endif %}
    <footer class="card-footer">
      <p class="footer-copy">
        <span id="year"></span> powered by elexify
      </p>
    </footer>
  </div>

<script>
(function(){
  var STR = {
    en: {
      subtitle_admin: 'Sign in to continue',
      subtitle_client: 'Client Login',
      username: 'Username', password: 'Password',
      login: 'Login', signing_in: 'Signing in...',
      invalid: 'Invalid username or password.',
      locked: 'Too many failed attempts. Please try again shortly.',
      req_failed: 'Login failed. Please try again.',
      switch_to_client: 'Login as Client instead',
      switch_to_admin: 'Back to Admin Login'
    },
    fa: {
      subtitle_admin: 'برای ادامه وارد شوید',
      subtitle_client: 'ورود کلاینت',
      username: 'نام کاربری', password: 'رمز عبور',
      login: 'ورود', signing_in: 'در حال ورود...',
      invalid: 'نام کاربری یا رمز عبور اشتباه است.',
      locked: 'تلاش‌های ناموفق زیاد. کمی بعد دوباره امتحان کنید.',
      req_failed: 'ورود ناموفق بود. دوباره تلاش کنید.',
      switch_to_client: 'ورود به‌عنوان کلاینت',
      switch_to_admin: 'بازگشت به ورود ادمین'
    }
  };
  var lang = (localStorage.getItem('ui-lang') === 'fa') ? 'fa' : 'en';

  function applyLang(){
    var s = STR[lang];
    document.documentElement.lang = lang;
    document.documentElement.dir = (lang === 'fa') ? 'rtl' : 'ltr';
    document.getElementById('langToggle').textContent = (lang === 'fa') ? 'EN' : 'FA';
    var showingClient = !document.getElementById('clientForm').classList.contains('hidden');
    document.getElementById('pageSubtitle').textContent = showingClient ? s.subtitle_client : s.subtitle_admin;
    document.getElementById('lblUser').textContent = s.username;
    document.getElementById('lblPass').textContent = s.password;
    document.getElementById('lblClientUser').textContent = s.username;
    document.getElementById('lblClientPass').textContent = s.password;
    document.getElementById('submitBtn').textContent = s.login;
    document.getElementById('clientSubmitBtn').textContent = s.login;
    document.getElementById('showClientLogin').textContent = s.switch_to_client;
    document.getElementById('showAdminLogin').textContent = s.switch_to_admin;
  }
  document.getElementById('langToggle').addEventListener('click', function(){
    lang = (lang === 'fa') ? 'en' : 'fa';
    try{ localStorage.setItem('ui-lang', lang); }catch(e){}
    applyLang();
  });

  document.getElementById('themeToggle').addEventListener('click', function(){
    var isDark = document.documentElement.getAttribute('data-theme') === 'dark';
    if(isDark){
      document.documentElement.removeAttribute('data-theme');
      try{ localStorage.setItem('ui-theme','light'); }catch(e){}
    } else {
      document.documentElement.setAttribute('data-theme','dark');
      try{ localStorage.setItem('ui-theme','dark'); }catch(e){}
    }
  });

  document.getElementById('togglePass').addEventListener('click', function(){
    var i = document.getElementById('password');
    i.type = (i.type === 'password') ? 'text' : 'password';
  });
  document.getElementById('toggleClientPass').addEventListener('click', function(){
    var i = document.getElementById('clientPassword');
    i.type = (i.type === 'password') ? 'text' : 'password';
  });

  function getNextUrl(){
    try{
      var params = new URLSearchParams(window.location.search);
      var next = params.get('next');
      if(next && next.startsWith('/') && !next.startsWith('//')) return next;
    } catch(e){}
    return '/';
  }

  document.getElementById('showClientLogin').addEventListener('click', function(){
    document.getElementById('adminForm').classList.add('hidden');
    document.getElementById('clientForm').classList.remove('hidden');
    document.getElementById('showClientLogin').classList.add('hidden');
    document.getElementById('showAdminLogin').classList.remove('hidden');
    applyLang();
  });
  document.getElementById('showAdminLogin').addEventListener('click', function(){
    document.getElementById('clientForm').classList.add('hidden');
    document.getElementById('adminForm').classList.remove('hidden');
    document.getElementById('showAdminLogin').classList.add('hidden');
    document.getElementById('showClientLogin').classList.remove('hidden');
    applyLang();
  });

  document.getElementById('adminForm').addEventListener('submit', function(ev){
    ev.preventDefault();
    var s = STR[lang];
    var btn = document.getElementById('submitBtn');
    var errBox = document.getElementById('errorBox');
    errBox.style.display = 'none';
    var user = document.getElementById('username').value;
    var pass = document.getElementById('password').value;
    btn.disabled = true; btn.textContent = s.signing_in;
    fetch('/login', {
      method: 'POST',
      headers: {'Content-Type': 'application/x-www-form-urlencoded'},
      body: 'username=' + encodeURIComponent(user) + '&password=' + encodeURIComponent(pass)
    }).then(function(res){
      return res.json().then(function(data){ return {status: res.status, data: data}; });
    }).then(function(r){
      if(r.data && r.data.ok){
        window.location.href = getNextUrl();
      } else {
        errBox.textContent = (r.status === 429) ? (r.data.msg || s.locked) : s.invalid;
        errBox.style.display = 'block';
        btn.disabled = false; btn.textContent = s.login;
      }
    }).catch(function(){
      errBox.textContent = s.req_failed;
      errBox.style.display = 'block';
      btn.disabled = false; btn.textContent = s.login;
    });
  });

  document.getElementById('clientForm').addEventListener('submit', function(ev){
    ev.preventDefault();
    var s = STR[lang];
    var btn = document.getElementById('clientSubmitBtn');
    var errBox = document.getElementById('clientErrorBox');
    errBox.style.display = 'none';
    var user = document.getElementById('clientUsername').value;
    var pass = document.getElementById('clientPassword').value;
    btn.disabled = true; btn.textContent = s.signing_in;
    fetch('/client_login', {
      method: 'POST',
      headers: {'Content-Type': 'application/json'},
      body: JSON.stringify({username: user, password: pass})
    }).then(function(res){
      return res.json().then(function(data){ return {status: res.status, data: data}; });
    }).then(function(r){
      if(r.data && r.data.ok){
        window.location.href = getNextUrl();
      } else {
        errBox.textContent = s.invalid;
        errBox.style.display = 'block';
        btn.disabled = false; btn.textContent = s.login;
      }
    }).catch(function(){
      errBox.textContent = s.req_failed;
      errBox.style.display = 'block';
      btn.disabled = false; btn.textContent = s.login;
    });
  });

  applyLang();
})();
</script>
{% if guest_enabled %}
<script>
(function(){
  var S = {
    en: {
      tab_login: 'Login', tab_guest: 'Guest Files',
      sub: 'Shared folder \u2014 no login needed',
      choose: 'Choose files', drop: 'or drop files here',
      up: '\u2B06 Up', refresh: '\u21BB Refresh',
      loading: 'Loading\u2026', empty: 'This folder is empty.',
      no_storage: 'Storage is not available right now.',
      upload_only: 'Downloads are disabled \u2014 upload only.',
      download: 'Download', exists: 'Already exists', uploading: 'Uploading',
      done: 'Done', failed: 'Failed',
      disabled: 'Guest access has been disabled.', list_failed: 'Could not load files.'
    },
    fa: {
      tab_login: '\u0648\u0631\u0648\u062F', tab_guest: '\u0641\u0627\u06CC\u0644\u200C\u0647\u0627\u06CC \u0645\u0647\u0645\u0627\u0646',
      sub: '\u067E\u0648\u0634\u0647 \u0627\u0634\u062A\u0631\u0627\u06A9\u06CC \u2014 \u0628\u062F\u0648\u0646 \u0646\u06CC\u0627\u0632 \u0628\u0647 \u0648\u0631\u0648\u062F',
      choose: '\u0627\u0646\u062A\u062E\u0627\u0628 \u0641\u0627\u06CC\u0644', drop: '\u06CC\u0627 \u0641\u0627\u06CC\u0644 \u0631\u0627 \u0627\u06CC\u0646\u062C\u0627 \u0631\u0647\u0627 \u06A9\u0646\u06CC\u062F',
      up: '\u2B06 \u0628\u0627\u0644\u0627', refresh: '\u21BB \u0628\u0627\u0632\u062E\u0648\u0627\u0646\u06CC',
      loading: '\u062F\u0631 \u062D\u0627\u0644 \u0628\u0627\u0631\u06AF\u0630\u0627\u0631\u06CC\u2026', empty: '\u0627\u06CC\u0646 \u067E\u0648\u0634\u0647 \u062E\u0627\u0644\u06CC \u0627\u0633\u062A.',
      no_storage: '\u062D\u0627\u0641\u0638\u0647 \u062F\u0631 \u062F\u0633\u062A\u0631\u0633 \u0646\u06CC\u0633\u062A.',
      upload_only: '\u062F\u0627\u0646\u0644\u0648\u062F \u063A\u06CC\u0631\u0641\u0639\u0627\u0644 \u0627\u0633\u062A \u2014 \u0641\u0642\u0637 \u0622\u067E\u0644\u0648\u062F.',
      download: '\u062F\u0627\u0646\u0644\u0648\u062F', exists: '\u0642\u0628\u0644\u0627\u064B \u0648\u062C\u0648\u062F \u062F\u0627\u0631\u062F', uploading: '\u062F\u0631 \u062D\u0627\u0644 \u0622\u067E\u0644\u0648\u062F',
      done: '\u0627\u0646\u062C\u0627\u0645 \u0634\u062F', failed: '\u0646\u0627\u0645\u0648\u0641\u0642',
      disabled: '\u062F\u0633\u062A\u0631\u0633\u06CC \u0645\u0647\u0645\u0627\u0646 \u063A\u06CC\u0631\u0641\u0639\u0627\u0644 \u0634\u062F\u0647 \u0627\u0633\u062A.', list_failed: '\u062F\u0631\u06CC\u0627\u0641\u062A \u0644\u06CC\u0633\u062A \u0641\u0627\u06CC\u0644\u200C\u0647\u0627 \u0646\u0627\u0645\u0648\u0641\u0642 \u0628\u0648\u062F.'
    }
  };
  function L(){ try{ return localStorage.getItem('ui-lang') === 'fa' ? 'fa' : 'en'; }catch(e){ return 'en'; } }
  function T(k){ return S[L()][k]; }
  function $(id){ return document.getElementById(id); }
  function enc(s){ return encodeURIComponent(s); }

  var st = null, dir = '/', guestActive = false, uploading = false;
  var CHUNK = 8 * 1024 * 1024;

  function fmt(b){
    if(!b) return '0 B';
    var u = ['B','KB','MB','GB','TB'], i = Math.min(u.length-1, Math.floor(Math.log(b)/Math.log(1024)));
    return (b/Math.pow(1024,i)).toFixed(i ? 1 : 0) + ' ' + u[i];
  }
  function joinPath(d, n){ return (d === '/' ? '' : d) + '/' + n; }

  function applyTexts(){
    $('tabLoginBtn').textContent = T('tab_login');
    $('tabGuestBtn').textContent = T('tab_guest');
    $('gSub').textContent = T('sub');
    $('gPickBtn').textContent = T('choose');
    $('gDropHint').textContent = T('drop');
    $('gUpBtn').textContent = T('up');
    $('gRefreshBtn').textContent = T('refresh');
  }

  function setMsg(text){ $('gMsg').textContent = text || ''; }

  function showGuest(){
    guestActive = true;
    ['adminForm','clientForm'].forEach(function(id){ $(id).classList.add('guest-hidden'); });
    document.querySelector('.switch-link').classList.add('guest-hidden');
    $('pageSubtitle').classList.add('guest-hidden');
    $('guestPanel').classList.remove('guest-hidden');
    document.querySelector('.card').classList.add('wide');
    $('tabGuestBtn').classList.add('active');
    $('tabLoginBtn').classList.remove('active');
    applyTexts();
    refreshStatus();
  }
  function showLogin(){
    guestActive = false;
    ['adminForm','clientForm'].forEach(function(id){ $(id).classList.remove('guest-hidden'); });
    document.querySelector('.switch-link').classList.remove('guest-hidden');
    $('pageSubtitle').classList.remove('guest-hidden');
    $('guestPanel').classList.add('guest-hidden');
    document.querySelector('.card').classList.remove('wide');
    $('tabLoginBtn').classList.add('active');
    $('tabGuestBtn').classList.remove('active');
  }

  function refreshStatus(){
    setMsg(T('loading'));
    return fetch('/guest/status').then(function(r){ return r.json(); }).then(function(s){
      st = s;
      if(!s.enabled){
        $('gUploadBox').classList.add('guest-hidden');
        $('gFilesBox').classList.add('guest-hidden');
        setMsg(T('disabled'));
        return;
      }
      if(!s.mounted){
        $('gUploadBox').classList.add('guest-hidden');
        $('gFilesBox').classList.add('guest-hidden');
        setMsg(T('no_storage'));
        return;
      }
      setMsg('');
      $('gUploadBox').classList.toggle('guest-hidden', !s.allow_upload);
      $('gFilesBox').classList.remove('guest-hidden');
      loadList();
    }).catch(function(){ setMsg(T('list_failed')); });
  }

  function loadList(){
    var list = $('gList');
    $('gPath').textContent = dir;
    $('gUpBtn').disabled = (dir === '/');
    list.innerHTML = '';
    var l = document.createElement('div'); l.className = 'g-note'; l.textContent = T('loading'); list.appendChild(l);
    return fetch('/guest/api/list?dir=' + enc(dir)).then(function(r){
      return r.json().then(function(j){ return {status: r.status, data: j}; });
    }).then(function(r){
      list.innerHTML = '';
      if(r.status === 403){ refreshStatus(); return; }
      if(!r.data.ok){
        if(dir !== '/'){ dir = '/'; return loadList(); }
        var e1 = document.createElement('div'); e1.className = 'g-note'; e1.textContent = T('list_failed'); list.appendChild(e1);
        return;
      }
      if(!r.data.entries.length){
        var e2 = document.createElement('div'); e2.className = 'g-note'; e2.textContent = T('empty'); list.appendChild(e2);
        return;
      }
      r.data.entries.forEach(function(en){
        var row = document.createElement('div');
        row.className = 'g-row' + (en.isdir ? ' dir' : '');
        var name = document.createElement('span'); name.className = 'g-name';
        name.textContent = (en.isdir ? '\uD83D\uDCC1 ' : '\uD83D\uDCC4 ') + en.name;
        row.appendChild(name);
        if(en.isdir){
          row.addEventListener('click', function(){ dir = joinPath(dir, en.name); loadList(); });
        } else {
          var sz = document.createElement('span'); sz.className = 'g-size'; sz.textContent = fmt(en.size);
          row.appendChild(sz);
          if(st && st.allow_download){
            var a = document.createElement('a');
            a.href = '/guest/download?file=' + enc(joinPath(dir, en.name));
            a.textContent = T('download');
            row.appendChild(a);
          }
        }
        list.appendChild(row);
      });
    }).catch(function(){
      list.innerHTML = '';
      var e3 = document.createElement('div'); e3.className = 'g-note'; e3.textContent = T('list_failed'); list.appendChild(e3);
    });
  }

  // ---------------- upload ----------------
  function xhrSend(url, body, onProg){
    return new Promise(function(resolve, reject){
      var x = new XMLHttpRequest();
      x.open('POST', url);
      x.setRequestHeader('Content-Type', 'application/octet-stream');
      x.upload.onprogress = function(e){ if(e.lengthComputable && onProg) onProg(e.loaded); };
      x.onload = function(){
        var j = null; try{ j = JSON.parse(x.responseText); }catch(e){}
        if(x.status >= 200 && x.status < 300 && (!j || j.ok !== false)) resolve(j);
        else reject(new Error((j && j.msg) || x.responseText || ('HTTP ' + x.status)));
      };
      x.onerror = function(){ reject(new Error('Network error')); };
      x.send(body);
    });
  }
  function randomId(){
    var a = new Uint8Array(16);
    (window.crypto || window.msCrypto).getRandomValues(a);
    return Array.prototype.map.call(a, function(b){ return ('0' + b.toString(16)).slice(-2); }).join('');
  }
  function makeItem(name){
    var box = document.createElement('div'); box.className = 'g-up-item';
    var top = document.createElement('div'); top.className = 'g-up-top';
    var n = document.createElement('span'); n.className = 'g-up-name'; n.textContent = name;
    var s = document.createElement('span'); s.className = 'g-up-state'; s.textContent = '0%';
    top.appendChild(n); top.appendChild(s);
    var p = document.createElement('div'); p.className = 'g-prog';
    var bar = document.createElement('div'); p.appendChild(bar);
    box.appendChild(top); box.appendChild(p);
    $('gUploads').appendChild(box);
    return {
      progress: function(pct){ bar.style.width = pct + '%'; s.textContent = T('uploading') + ' ' + Math.round(pct) + '%'; },
      done: function(){ bar.style.width = '100%'; s.className = 'g-up-state'; s.textContent = T('done'); },
      fail: function(msg){ s.className = 'g-up-state err'; s.textContent = T('failed') + (msg ? ': ' + msg : ''); }
    };
  }

  async function uploadOne(file, targetDir){
    var ui = makeItem(file.name);
    var q = 'dir=' + enc(targetDir) + '&filename=' + enc(file.name);
    try{
      var exr = await fetch('/guest/api/check_exists?' + q);
      var ex = await exr.json();
      if(!exr.ok) throw new Error(ex.msg || ('HTTP ' + exr.status));
      if(ex.exists){ ui.fail(T('exists')); return; }
      if(file.size === 0){
        await xhrSend('/guest/upload?' + q + '&size=0', new Blob([]), null);
        ui.done();
        return;
      }
      var id = randomId();
      var total = Math.ceil(file.size / CHUNK);
      try{
        for(var i = 0; i < total; i++){
          var start = i * CHUNK;
          var blob = file.slice(start, Math.min(file.size, start + CHUNK));
          var url = '/guest/upload/chunk?' + q + '&upload_id=' + id + '&total_size=' + file.size +
                    '&total_chunks=' + total + '&chunk_index=' + i;
          await xhrSend(url, blob, function(loaded){ ui.progress((start + loaded) / file.size * 100); });
        }
        var cr = await fetch('/guest/upload/complete', {
          method: 'POST', headers: {'Content-Type': 'application/json'},
          body: JSON.stringify({upload_id: id})
        });
        var cj = await cr.json().catch(function(){ return {}; });
        if(!cr.ok || cj.ok === false) throw new Error(cj.msg || ('HTTP ' + cr.status));
        ui.done();
      } catch(err){
        try{
          await fetch('/guest/upload/cancel', {
            method: 'POST', headers: {'Content-Type': 'application/json'},
            body: JSON.stringify({upload_id: id})
          });
        }catch(e2){}
        throw err;
      }
    } catch(err){
      ui.fail(err && err.message ? err.message : '');
    }
  }

  async function handleFiles(files){
    if(uploading || !files || !files.length) return;
    if(!st || !st.allow_upload) return;
    uploading = true;
    $('gPickBtn').disabled = true;
    var targetDir = dir;
    var arr = Array.prototype.slice.call(files);
    for(var i = 0; i < arr.length; i++){ await uploadOne(arr[i], targetDir); }
    uploading = false;
    $('gPickBtn').disabled = false;
    $('gFileInput').value = '';
    loadList();
  }

  // ---------------- wiring ----------------
  $('tabGuestBtn').addEventListener('click', showGuest);
  $('tabLoginBtn').addEventListener('click', showLogin);
  $('gUpBtn').addEventListener('click', function(){
    if(dir === '/') return;
    var parts = dir.split('/').filter(Boolean); parts.pop();
    dir = parts.length ? '/' + parts.join('/') : '/';
    loadList();
  });
  $('gRefreshBtn').addEventListener('click', refreshStatus);
  $('gPickBtn').addEventListener('click', function(){ $('gFileInput').click(); });
  $('gFileInput').addEventListener('change', function(){ handleFiles(this.files); });
  var drop = $('gDrop');
  ['dragenter','dragover'].forEach(function(ev){
    drop.addEventListener(ev, function(e){ e.preventDefault(); drop.classList.add('over'); });
  });
  ['dragleave','drop'].forEach(function(ev){
    drop.addEventListener(ev, function(e){ e.preventDefault(); drop.classList.remove('over'); });
  });
  drop.addEventListener('drop', function(e){ handleFiles(e.dataTransfer && e.dataTransfer.files); });
  // The existing language toggle updates localStorage first (its handler is
  // registered earlier), so we only need to refresh our own texts afterwards.
  $('langToggle').addEventListener('click', function(){
    applyTexts();
    if(guestActive && st && st.enabled && st.mounted) loadList();
  });
  applyTexts();
})();
</script>
{% endif %}
</body>
</html>
"""
# -----------------------------
# Flask App
# -----------------------------
app = Flask(__name__)
current_mount = None
_app_dir = os.path.abspath(os.path.dirname(__file__))

# -----------------------------
# Chunked Upload: in-memory session tracking
# -----------------------------
# No resume support is required: sessions live only in memory, keyed by the
# client-generated upload_id. If the server restarts mid-upload the session
# is simply gone and any leftover ".upload" file is orphaned; the next
# attempt (a new upload_id, chunk_index 0) removes it and starts fresh.
# A request body larger than one chunk (plus a little slack for JSON/small
# form posts) is rejected outright by Flask/Werkzeug before it ever reaches
# our view functions, which is what keeps every individual HTTP request
# under Cloudflare Tunnel's limit.
# Keep the request limit only slightly above one chunk. This prevents an
# accidentally oversized request from consuming a large amount of RAM while
# still allowing normal 32 MiB chunk requests through Cloudflare Tunnel.
app.config['MAX_CONTENT_LENGTH'] = CHUNK_SIZE + (512 * 1024)

upload_sessions = {}
upload_sessions_lock = threading.Lock()

# -----------------------------
# Chunked Upload: concurrency / queueing control
# -----------------------------
# The Pi's bottleneck under many simultaneous uploads is USB disk throughput
# and CPU, not how many HTTP connections it can accept. If every connected
# user's chunks were written to disk at the same time, the drive would
# thrash and the whole device (web UI included) would bog down. Instead,
# only MAX_CONCURRENT_UPLOAD_WRITES chunk writes are allowed to touch the
# disk at once; any additional chunk requests simply block on this
# semaphore - i.e. they queue - until a slot frees up, then proceed in turn.
# This does NOT block the rest of the app: listing files, settings, login,
# etc. keep responding normally because the server runs threaded and only
# the actual disk-write step is gated.
# One USB write stream at a time is intentional for Pi Zero W. Flask remains
# threaded, so other users can still browse, login, list files, etc. while a
# chunk is queued here. More simultaneous disk writers would usually reduce
# reliability and throughput on the Pi Zero W's shared USB bus/storage.
MAX_CONCURRENT_UPLOAD_WRITES = 3
upload_write_semaphore = threading.BoundedSemaphore(MAX_CONCURRENT_UPLOAD_WRITES)


def _abort_upload_session(upload_id, session):
    """Best-effort teardown of a chunked upload session: closes the handle
    and deletes the partial .upload file so a failed/aborted upload never
    leaves anything behind under the final filename."""
    with upload_sessions_lock:
        upload_sessions.pop(upload_id, None)
    session["active"] = False
    try:
        session["file_handle"].close()
    except Exception:
        pass
    try:
        if os.path.exists(session["upload_path"]):
            os.remove(session["upload_path"])
    except Exception:
        pass


def cleanup_orphaned_uploads(mount_root):
    """Remove any leftover *.upload temp files on a freshly (re)mounted USB
    drive. These can only be orphans of a previous run (network drop,
    Cloudflare/tunnel error, server crash, Pi shutdown, etc.) because chunked
    upload sessions live only in memory and never survive a restart."""
    if not mount_root or not os.path.isdir(mount_root):
        return
    try:
        for root, dirs, files in os.walk(mount_root):
            for name in files:
                if name.endswith(UPLOAD_FILE_SUFFIX):
                    try:
                        os.remove(os.path.join(root, name))
                    except Exception:
                        pass
    except Exception:
        pass

# -----------------------------
# SECURITY: secret key management
# -----------------------------
SECRET_KEY_FILE = os.path.join(SETTINGS_DIR, ".secret_key")

def _load_or_create_secret_key():
    try:
        if os.path.exists(SECRET_KEY_FILE):
            with open(SECRET_KEY_FILE, "r", encoding="utf-8") as f:
                key = f.read().strip()
                if key:
                    return key
        key = secrets.token_hex(32)
        fd = os.open(SECRET_KEY_FILE, os.O_WRONLY | os.O_CREAT | os.O_TRUNC, 0o600)
        with os.fdopen(fd, "w", encoding="utf-8") as f:
            f.write(key)
        try:
            os.chmod(SECRET_KEY_FILE, 0o600)
        except Exception:
            pass
        return key
    except Exception as e:
        print("[SECURITY][WARN] Could not persist secret key, using ephemeral key:", e)
        return secrets.token_hex(32)

app.secret_key = _load_or_create_secret_key()

# Harden session cookie behaviour
app.config.update(
    SESSION_COOKIE_HTTPONLY=True,
    SESSION_COOKIE_SAMESITE="Lax",
    # Persistent login: the installed app / browser stays signed in until the user presses
    # Logout (or the admin changes the password). 400 days is the maximum browsers keep a
    # cookie; the lifetime is renewed on every request, so an active device never expires.
    PERMANENT_SESSION_LIFETIME=timedelta(days=400),
    SESSION_REFRESH_EACH_REQUEST=True,
)

# CSRF protection for file-management actions
def _get_csrf_token():
    token = session.get("_csrf_token")
    if not token:
        token = secrets.token_urlsafe(32)
        session["_csrf_token"] = token
    return token

def _require_csrf():
    expected = session.get("_csrf_token")
    supplied = request.headers.get("X-CSRF-Token") or request.form.get("csrf_token")
    if (
        not expected
        or not supplied
        or not secrets.compare_digest(str(expected), str(supplied))
    ):
        abort(403)

def check_login(user, pwd):
    """
    SECURITY: passwords are never compared or stored as plain text. The
    admin password is verified against its Werkzeug hash only.
    """
    s = load_settings()
    stored_user = s.get("admin_user", DEFAULT_ADMIN_USERNAME)
    stored_hash = s.get("admin_pass_hash") or DEFAULT_ADMIN_PASSWORD_HASH
    ok_user = secrets.compare_digest(str(user or ""), str(stored_user))
    ok_pass = check_password_hash(stored_hash, pwd or "")
    return ok_user and ok_pass

def is_logged_in():
    """
    Admin/device session check. Client sessions must never be treated
    as admin sessions, even if a session contains conflicting flags.
    """
    if session.get("client_id") is not None:
        return False
    if not session.get("logged_in"):
        return False
    s = load_settings()
    current_version = s.get("admin_auth_version", DEFAULT_ADMIN_AUTH_VERSION)
    if session.get("auth_version") != current_version:
        session.clear()
        return False
    return True

# -----------------------------
# Client Authentication Helpers
# -----------------------------
def get_client_auth():
    """Return the client_auth dict from settings."""
    s = load_settings()
    return s.get("client_auth", {})

def save_client_auth(auth):
    s = load_settings()
    s["client_auth"] = auth
    return save_settings(s)

def find_client_by_username(username):
    """Find client by username (case-insensitive)."""
    auth = get_client_auth()
    username_lower = username.lower()
    for cid, data in auth.items():
        if data.get("username", "").lower() == username_lower:
            return cid, data
    return None, None

def get_client_by_id(cid):
    auth = get_client_auth()
    return auth.get(cid)

def authenticate_client(username, password):
    cid, data = find_client_by_username(username)
    if not data:
        return None
    # Verify password hash
    if check_password_hash(data.get("password_hash", ""), password):
        return cid, data
    return None

def is_client_logged_in():
    """A client session is valid only while its account still exists."""
    client_id = session.get("client_id")
    if client_id is None:
        return False

    if not get_client_by_id(client_id):
        session.clear()
        return False

    return True

def is_authenticated():
    """
    True if there is ANY valid session for the Web UI — either the main
    Admin/Device login or a separate restricted Client login. Used by the
    global authentication gate to decide whether the app (as opposed to
    only the Login Page) may be shown/used. Admin-only areas (Settings,
    Client Management, Network/Hotspot, Update, Activity Log) additionally
    require is_logged_in() specifically via @login_required.
    """
    return is_logged_in() or is_client_logged_in()

def get_current_client_id():
    return session.get("client_id")

# Override get_effective_settings to consider client login
def get_effective_settings():
    """
    Merge: global settings -> client-specific overrides (if a client is logged in).
    Client-specific overrides have highest priority.
    """
    s = load_settings()
    # Guest (no-login) requests get ONLY the two guest permissions; every
    # other permission is forced off, whatever the global settings say.
    if is_guest_request():
        cfg = _guest_settings()
        guest_eff = {k: False for k in PERMISSION_KEYS}
        guest_eff["allow_upload"] = cfg["allow_upload"]
        guest_eff["allow_download"] = cfg["allow_download"]
        return guest_eff
    # Start with global
    effective = dict(s)
    # Apply client login overrides
    client_id = get_current_client_id()
    if client_id:
        client_data = get_client_by_id(client_id)
        if client_data and "permissions" in client_data:
            perms = client_data["permissions"]
            for key in PERMISSION_KEYS:
                if key in perms and perms[key] is not None:
                    effective[key] = bool(perms[key])
    return effective

# Override my_todos to consider client login
def get_todos_for_request():
    """Return tasks assigned to the currently logged-in client (if any)."""
    client_id = get_current_client_id()
    if client_id:
        client_data = get_client_by_id(client_id)
        if client_data and "tasks" in client_data:
            return client_data["tasks"]
    return []

# -----------------------------
# SECURITY: brute-force protection for /login
# -----------------------------
_LOGIN_MAX_ATTEMPTS = 5
_LOGIN_LOCKOUT_SECONDS = 300
_login_attempts = {}
_login_attempts_lock = threading.Lock()

def _client_ip():
    return request.remote_addr or "unknown"

def _is_locked_out(ip):
    with _login_attempts_lock:
        rec = _login_attempts.get(ip)
        if not rec:
            return False, 0
        count, first_ts, locked_until = rec
        if locked_until and time.time() < locked_until:
            return True, int(locked_until - time.time())
        return False, 0

def _register_failed_login(ip):
    with _login_attempts_lock:
        count, first_ts, locked_until = _login_attempts.get(ip, (0, time.time(), 0))
        count += 1
        if count >= _LOGIN_MAX_ATTEMPTS:
            locked_until = time.time() + _LOGIN_LOCKOUT_SECONDS
            count = 0
            first_ts = time.time()
        _login_attempts[ip] = (count, first_ts, locked_until)

def _clear_failed_login(ip):
    with _login_attempts_lock:
        _login_attempts.pop(ip, None)

# -----------------------------
# Connection type (Internet via VPS/WireGuard  vs  Local hotspot/LAN)
# -----------------------------
# How a request is classified (first match wins):
#   1. The TCP peer is inside a WireGuard subnet       -> "internet"
#      (subnets are auto-detected from interfaces named wg*, plus the
#       optional EXTRA_INTERNET_SUBNETS below)
#   2. The TCP peer is a public (global) address       -> "internet"
#   3. The TCP peer is loopback (local nginx on the Pi) and either a proxy
#      header is present or the Host header is a real domain name
#      (not an IP / localhost / *.local)               -> "internet"
#   4. Everything else (hotspot 10.42.0.x, home LAN ...) -> "local"
# Proxy headers from any other (untrusted) peer are ignored, so a hotspot
# user cannot fake an "internet" connection.
import ipaddress

WG_INTERFACE_PREFIXES = ("wg",)
EXTRA_INTERNET_SUBNETS = ()          # e.g. ("10.8.0.0/24",) if auto-detect is not enough
PRESENCE_ONLINE_SECONDS = 45         # no heartbeat for this long -> offline
PRESENCE_FORGET_SECONDS = 6 * 3600   # drop stale sessions from memory
_PROXY_HEADERS = ("X-Forwarded-For", "X-Real-IP", "CF-Connecting-IP", "Forwarded")

_wg_nets_cache = {"ts": 0.0, "nets": []}

def _wg_networks():
    now = time.time()
    if now - _wg_nets_cache["ts"] < 30:
        return _wg_nets_cache["nets"]
    nets = []
    for n in EXTRA_INTERNET_SUBNETS:
        try:
            nets.append(ipaddress.ip_network(n, strict=False))
        except Exception:
            pass
    try:
        rc, out = run_cmd_out("ip -o -4 addr show", timeout=3)
        if rc == 0:
            for line in out.splitlines():
                parts = line.split()
                # "3: wg0    inet 10.8.0.2/24 ..."
                if len(parts) >= 4 and parts[2] == "inet" and parts[1].startswith(WG_INTERFACE_PREFIXES):
                    try:
                        nets.append(ipaddress.ip_network(parts[3], strict=False))
                    except Exception:
                        pass
    except Exception:
        pass
    _wg_nets_cache["ts"] = now
    _wg_nets_cache["nets"] = nets
    return nets

def _peer_ip():
    """Raw TCP peer address (never spoofable by the client)."""
    return request.remote_addr or ""

def _real_client_ip():
    """
    Best-effort address of the actual user. Forwarded headers are trusted
    ONLY when the TCP peer is a WireGuard/loopback address (i.e. our own VPS).
    """
    peer = _peer_ip()
    try:
        pip = ipaddress.ip_address(peer)
        trusted = pip.is_loopback or any(pip in n for n in _wg_networks())
    except Exception:
        trusted = False
    if trusted:
        xff = request.headers.get("X-Forwarded-For", "")
        cand = (xff.split(",")[0].strip() if xff else "") or request.headers.get("X-Real-IP", "").strip() \
               or request.headers.get("CF-Connecting-IP", "").strip()
        if cand:
            try:
                ipaddress.ip_address(cand)
                return cand
            except Exception:
                pass
    return peer or "unknown"

def _connection_type():
    """Return 'internet' or 'local' for the current request."""
    try:
        peer = _peer_ip()
        try:
            pip = ipaddress.ip_address(peer)
        except Exception:
            return "local"
        if any(pip in n for n in _wg_networks()):
            return "internet"
        if pip.is_loopback:
            # local reverse proxy (nginx on the Pi) -> proxy headers are trustworthy
            if any(request.headers.get(h) for h in _PROXY_HEADERS):
                return "internet"
            host = (request.host or "").split(":")[0].strip().lower()
            if host and host not in ("localhost",) and not host.endswith(".local"):
                try:
                    ipaddress.ip_address(host)
                except Exception:
                    return "internet"
            return "local"
        if pip.is_global:
            return "internet"
        return "local"
    except Exception:
        return "local"

# -----------------------------
# Client presence (online / offline + how they are connected)
# -----------------------------
# In-memory only: {client_id: {session_id: {...}}}. It is rebuilt by the
# page heartbeat, so a restart simply shows everybody offline until the
# next heartbeat (~20 s).
_presence = {}
_presence_lock = threading.Lock()

def _touch_presence():
    """Mark the current client session as seen now. Safe to call often."""
    cid = session.get("client_id")
    if cid is None:
        return
    sid = session.get("presence_sid")
    if not sid:
        sid = secrets.token_hex(8)
        session["presence_sid"] = sid
        session.modified = True
    now = time.time()
    rec = {
        "last_seen": now,
        "ip": _real_client_ip(),
        "conn": _connection_type(),
        "ua": (request.headers.get("User-Agent", "") or "")[:120],
    }
    with _presence_lock:
        sessions = _presence.setdefault(cid, {})
        old = sessions.get(sid)
        rec["since"] = old["since"] if old else now
        sessions[sid] = rec
        # prune stale entries
        for k in [k for k, v in sessions.items() if now - v["last_seen"] > PRESENCE_FORGET_SECONDS]:
            sessions.pop(k, None)

def _drop_presence_for_current_session():
    cid = session.get("client_id")
    sid = session.get("presence_sid")
    if cid is None or not sid:
        return
    with _presence_lock:
        sessions = _presence.get(cid)
        if sessions:
            sessions.pop(sid, None)
            if not sessions:
                _presence.pop(cid, None)

def _presence_summary(cid):
    """Summary dict for one client id: online flag, connection type(s), IPs."""
    now = time.time()
    with _presence_lock:
        sessions = list((_presence.get(cid) or {}).values())
    live = [x for x in sessions if now - x["last_seen"] <= PRESENCE_ONLINE_SECONDS]
    last_seen = max([x["last_seen"] for x in sessions], default=0)
    conns = sorted({x["conn"] for x in live})
    if not conns:
        conn = ""
    elif len(conns) == 1:
        conn = conns[0]
    else:
        conn = "both"
    return {
        "online": bool(live),
        "conn": conn,                      # "", "internet", "local", "both"
        "devices": len(live),
        "ips": sorted({x["ip"] for x in live}),
        "last_seen": last_seen or None,
        "last_seen_ago": int(now - last_seen) if last_seen else None,
    }

# -----------------------------
# SECURITY: brute-force protection for /client_login (same policy as admin)
# -----------------------------
_CLIENT_LOGIN_MAX_ATTEMPTS = _LOGIN_MAX_ATTEMPTS
_CLIENT_LOGIN_LOCKOUT_SECONDS = _LOGIN_LOCKOUT_SECONDS
_client_login_attempts = {}
_client_login_lock = threading.Lock()

def _client_is_locked_out(key):
    with _client_login_lock:
        rec = _client_login_attempts.get(key)
        if not rec:
            return False, 0
        count, first_ts, locked_until = rec
        if locked_until and time.time() < locked_until:
            return True, int(locked_until - time.time()) + 1
        return False, 0

def _client_register_failed_login(key):
    """Returns the number of failed attempts left before lockout (0 = just locked)."""
    with _client_login_lock:
        count, first_ts, locked_until = _client_login_attempts.get(key, (0, time.time(), 0))
        count += 1
        left = _CLIENT_LOGIN_MAX_ATTEMPTS - count
        if count >= _CLIENT_LOGIN_MAX_ATTEMPTS:
            locked_until = time.time() + _CLIENT_LOGIN_LOCKOUT_SECONDS
            count = 0
            first_ts = time.time()
            left = 0
        _client_login_attempts[key] = (count, first_ts, locked_until)
        return left

def _client_clear_failed_login(key):
    with _client_login_lock:
        _client_login_attempts.pop(key, None)

# -----------------------------
# Per-client storage quota, bound to the connected memory
# -----------------------------
# * The admin assigns every client an upload space (min 100 MB, max = the
#   capacity of the memory that is connected right now).
# * A client may upload only while it has an ACTIVE quota and only while
#   (files it uploaded) + (uploads in progress) + (new file) <= its quota.
# * The quotas are bound to the memory that was connected when they were
#   assigned (capacity, plus filesystem UUID when available). As soon as a
#   different memory shows up, ALL quotas are deleted, so clients cannot
#   upload until the admin assigns space again.
# * Admin and Guest uploads are not affected by quotas.
CLIENT_QUOTA_FILE = os.path.join(SETTINGS_DIR, "client_quota.json")
CLIENT_QUOTA_MIN_BYTES = 100 * 1024 * 1024
CLIENT_UPLOAD_REQUIRES_QUOTA = True     # False -> clients without a quota upload freely (old behaviour)
QUOTA_BIND_UUID = True                  # also treat a different filesystem UUID as "another memory"
QUOTA_FREE_MARGIN_BYTES = 8 * 1024 * 1024

_quota_lock = threading.RLock()
_quota_state = None
_quota_fp_cache = {"ts": 0.0, "mount": None, "fp": None}

def _quota_fmt(b):
    b = float(b)
    for unit in ("B", "KB", "MB", "GB", "TB"):
        if b < 1024 or unit == "TB":
            return f"{b:.2f} {unit}" if unit != "B" else f"{int(b)} B"
        b /= 1024

def _quota_empty():
    return {"version": 1, "device": None, "clients": {}}

def _quota_get():
    """In-memory state (loaded lazily from disk). Caller holds _quota_lock."""
    global _quota_state
    if _quota_state is None:
        st = _quota_empty()
        try:
            if os.path.exists(CLIENT_QUOTA_FILE):
                with open(CLIENT_QUOTA_FILE, "r", encoding="utf-8") as f:
                    data = json.load(f)
                if isinstance(data, dict) and isinstance(data.get("clients"), dict):
                    st["device"] = data.get("device") if isinstance(data.get("device"), dict) else None
                    for cid, ent in data["clients"].items():
                        if isinstance(ent, dict):
                            ent.setdefault("files", {})
                            st["clients"][cid] = ent
        except Exception as e:
            print("[QUOTA] failed to read quota file:", e)
        _quota_state = st
    return _quota_state

def _quota_save(st):
    """Atomic write. Caller holds _quota_lock."""
    try:
        os.makedirs(os.path.dirname(CLIENT_QUOTA_FILE), exist_ok=True)
        tmp = CLIENT_QUOTA_FILE + ".tmp"
        fd = os.open(tmp, os.O_WRONLY | os.O_CREAT | os.O_TRUNC, 0o600)
        with os.fdopen(fd, "w", encoding="utf-8") as f:
            json.dump(st, f)
        os.replace(tmp, CLIENT_QUOTA_FILE)
        return True
    except Exception as e:
        print("[QUOTA] failed to save quota file:", e)
        return False

def _device_fp(force=False):
    """Fingerprint of the connected memory: {"capacity": bytes, "uuid": str}, or None."""
    mnt = current_mount
    if not mnt:
        return None
    now = time.time()
    c = _quota_fp_cache
    if not force and c["mount"] == mnt and now - c["ts"] < 5:
        return c["fp"]
    fp = None
    try:
        st = os.statvfs(mnt)
        uuid = ""
        if shutil.which("findmnt"):
            rc, out = run_cmd_out(f"findmnt -n -o UUID -T {shlex.quote(mnt)}", timeout=3)
            if rc == 0 and out.strip():
                uuid = out.strip().splitlines()[0].strip()
        fp = {"capacity": int(st.f_blocks * st.f_frsize), "uuid": uuid}
    except Exception:
        fp = None
    c["ts"], c["mount"], c["fp"] = now, mnt, fp
    return fp

def _fp_equal(a, b):
    if not a or not b:
        return False
    try:
        if int(a.get("capacity", 0)) != int(b.get("capacity", 0)):
            return False
    except Exception:
        return False
    if QUOTA_BIND_UUID and a.get("uuid") and b.get("uuid") and a["uuid"] != b["uuid"]:
        return False
    return True

def _quota_sync_device():
    """
    If a memory different from the one the quotas were assigned for is
    connected now, delete ALL quotas. Returns True when something was reset.
    Nothing happens while no memory is connected.
    """
    fp = _device_fp()
    if fp is None:
        return False
    with _quota_lock:
        st = _quota_get()
        dev = st.get("device")
        if dev is not None and _fp_equal(dev, fp):
            return False
        if dev is None and not st["clients"]:
            return False
        had = len(st["clients"])
        _quota_state_new = _quota_empty()
        st.clear()
        st.update(_quota_state_new)
        _quota_save(st)
    try:
        log_activity("quota_reset_memory_changed",
                     f"different memory connected ({_quota_fmt(fp['capacity'])}); {had} quota(s) removed",
                     username="System", ip="")
    except Exception:
        pass
    return True

def _quota_parse_mb(val, client_id=None):
    """(ok, bytes | None | error message). Empty / 0 means 'no upload space'."""
    if val is None or (isinstance(val, str) and not val.strip()):
        return True, None
    try:
        mb = float(val)
    except (TypeError, ValueError):
        return False, "Invalid quota value"
    if mb != mb or mb in (float("inf"), float("-inf")) or mb < 0:
        return False, "Invalid quota value"
    if mb == 0:
        return True, None
    b = int(mb * 1024 * 1024)
    if b < CLIENT_QUOTA_MIN_BYTES:
        return False, "Minimum quota is 100 MB"
    fp = _device_fp(force=True)
    if fp is None:
        return False, "Connect the memory first: a quota can only be assigned for a connected memory"
    _quota_sync_device()
    if b > fp["capacity"]:
        return False, f"Quota cannot exceed the capacity of the connected memory ({_quota_fmt(fp['capacity'])})"
    max_b = _quota_assignable(client_id)
    if b > max_b:
        return False, (f"Not enough free space on the connected memory: at most {_quota_fmt(max_b)} can be "
                       f"assigned to this user (space already promised to other users is not available)")
    return True, b

def _quota_apply(client_id, quota_bytes, username=""):
    """Assign (or, with None, remove) a client's quota for the connected memory."""
    _quota_sync_device()
    fp = _device_fp(force=True)
    with _quota_lock:
        st = _quota_get()
        if not quota_bytes:
            st["clients"].pop(client_id, None)
        else:
            if fp is None:
                raise ValueError("No memory connected")
            st["device"] = {"capacity": fp["capacity"], "uuid": fp["uuid"]}
            ent = st["clients"].setdefault(client_id, {"files": {}})
            ent["quota_bytes"] = int(quota_bytes)
            ent["assigned_at"] = time.time()
            ent.setdefault("files", {})
        if not st["clients"]:
            st["device"] = None
        _quota_save(st)
    try:
        log_activity("quota_assigned" if quota_bytes else "quota_removed",
                     f"{username}: {_quota_fmt(quota_bytes)}" if quota_bytes else username,
                     username=_tm_admin_name())
    except Exception:
        pass

def _quota_remove_client(client_id):
    with _quota_lock:
        st = _quota_get()
        if st["clients"].pop(client_id, None) is not None:
            if not st["clients"]:
                st["device"] = None
            _quota_save(st)

def _quota_rel(abs_path):
    """Path of a file relative to the real mount root (the ledger key), or None."""
    try:
        if not current_mount:
            return None
        base = os.path.realpath(current_mount)
        rel = os.path.relpath(os.path.realpath(abs_path), base)
        if rel == "." or rel.startswith(".."):
            return None
        return rel.replace(os.sep, "/")
    except Exception:
        return None

def _quota_used_unlocked(st, ent):
    """Bytes this client still occupies (files that were deleted are dropped from the ledger)."""
    files = ent.get("files") or {}
    if not current_mount or not os.path.ismount(current_mount):
        return sum(int(v) for v in files.values())
    base = os.path.realpath(current_mount)
    total, dead = 0, []
    for rel in list(files.keys()):
        pth = os.path.join(base, rel)
        try:
            if os.path.isfile(pth):
                total += os.path.getsize(pth)
            else:
                dead.append(rel)
        except OSError:
            dead.append(rel)
    if dead:
        for r in dead:
            files.pop(r, None)
        _quota_save(st)
    return total

def _quota_reserved_unlocked(client_id, exclude_id=None):
    """Bytes promised by this client's uploads in progress. Caller holds upload_sessions_lock."""
    total = 0
    for uid, sess in upload_sessions.items():
        if uid == exclude_id or not sess.get("active", True):
            continue
        if sess.get("client_id") == client_id:
            total += int(sess.get("total_size") or 0)
    return total

def _quota_client_info(client_id, with_usage=True):
    fp = _device_fp()
    with _quota_lock:
        st = _quota_get()
        ent = st["clients"].get(client_id)
        assigned = bool(ent and ent.get("quota_bytes"))
        dev_ok = fp is not None and st.get("device") is not None and _fp_equal(st["device"], fp)
        info = {
            "assigned": assigned,
            "active": bool(assigned and dev_ok),
            "enforced": bool(CLIENT_UPLOAD_REQUIRES_QUOTA or assigned),
            "mounted": fp is not None,
            "quota_bytes": int(ent["quota_bytes"]) if assigned else 0,
            "used_bytes": 0,
            "remaining_bytes": 0,
        }
        if assigned and with_usage:
            used = _quota_used_unlocked(st, ent)
            info["used_bytes"] = used
            info["remaining_bytes"] = max(0, info["quota_bytes"] - used)
    return info

def _quota_assignable(client_id=None):
    """
    Largest quota (bytes) that can still be promised to `client_id` (None = a new client).
    = what this client already occupies + the real free space of the memory
      - the part of every OTHER client's quota that is promised but not used yet.
    So the sum of all quotas can never be larger than the space that really exists.
    """
    fp = _device_fp(force=True)
    if fp is None or not current_mount:
        return 0
    try:
        free = int(shutil.disk_usage(current_mount).free)
    except Exception:
        return 0
    free = max(0, free - QUOTA_FREE_MARGIN_BYTES)
    with _quota_lock:
        st = _quota_get()
        others_left = 0
        mine_used = 0
        for cid, ent in st["clients"].items():
            qb = int(ent.get("quota_bytes") or 0)
            if not qb:
                continue
            used = _quota_used_unlocked(st, ent)
            if cid == client_id:
                mine_used = used
            else:
                others_left += max(0, qb - used)
    return int(max(0, min(fp["capacity"], mine_used + max(0, free - others_left))))

def _quota_device_info(client_id=None):
    _quota_sync_device()
    fp = _device_fp()
    free = 0
    if fp is not None:
        try:
            free = int(shutil.disk_usage(current_mount).free)
        except Exception:
            free = 0
    with _quota_lock:
        st = _quota_get()
        allocated = sum(int(e.get("quota_bytes") or 0) for e in st["clients"].values())
    return {
        "mounted": fp is not None,
        "capacity": fp["capacity"] if fp else 0,
        "free": free,
        "allocated": allocated,
        "assignable": _quota_assignable(client_id),
        "min_bytes": CLIENT_QUOTA_MIN_BYTES,
    }

def _quota_for_list():
    """Quota block for /api/list (client sessions only)."""
    try:
        cid = get_current_client_id()
        if cid is None:
            return None
        _quota_sync_device()
        return _quota_client_info(cid)
    except Exception:
        return None

def _quota_check_upload(total_size, reserved_bytes=0):
    """
    Gate for every client upload. Returns None when the upload may proceed,
    otherwise (message, http_status). Admin / guest requests are never blocked.
    """
    cid = get_current_client_id()
    if cid is None:
        return None
    try:
        _quota_sync_device()
        info = _quota_client_info(cid)
        if not info["active"]:
            if not info["assigned"] and not CLIENT_UPLOAD_REQUIRES_QUOTA:
                return None
            return ("Upload is not available: no storage space is assigned to your account for the "
                    "connected memory. Please ask the administrator to assign space.", 403)
        need = int(total_size or 0)
        if info["used_bytes"] + int(reserved_bytes) + need > info["quota_bytes"]:
            left = max(0, info["quota_bytes"] - info["used_bytes"] - int(reserved_bytes))
            return (f"Storage quota exceeded: your space is {_quota_fmt(info['quota_bytes'])}, "
                    f"{_quota_fmt(left)} left, this file needs {_quota_fmt(need)}.", 413)
        try:
            if shutil.disk_usage(current_mount).free < need + QUOTA_FREE_MARGIN_BYTES:
                return ("Not enough free space on the connected memory.", 507)
        except Exception:
            pass
        return None
    except Exception as e:
        print("[QUOTA] check failed:", e)
        return ("Quota check failed", 500)

def _quota_record_upload(final_path, size):
    """A finished upload: the file now belongs to the uploader (or to nobody for admin/guest)."""
    try:
        rel = _quota_rel(final_path)
        if not rel:
            return
        cid = get_current_client_id()
        with _quota_lock:
            st = _quota_get()
            for ent in st["clients"].values():
                ent["files"].pop(rel, None)
            if cid and cid in st["clients"] and st["clients"][cid].get("quota_bytes"):
                st["clients"][cid]["files"][rel] = int(size)
            _quota_save(st)
    except Exception as e:
        print("[QUOTA] record failed:", e)

def _quota_forget_rel(rel):
    """A file/folder was deleted: free its space in every ledger."""
    if not rel:
        return
    try:
        with _quota_lock:
            st = _quota_get()
            changed = False
            pref = rel + "/"
            for ent in st["clients"].values():
                for k in [k for k in ent["files"] if k == rel or k.startswith(pref)]:
                    ent["files"].pop(k, None)
                    changed = True
            if changed:
                _quota_save(st)
    except Exception as e:
        print("[QUOTA] forget failed:", e)

def _quota_move_rel(old_rel, new_rel):
    """A file/folder was renamed: keep its owner."""
    if not old_rel or not new_rel or old_rel == new_rel:
        return
    try:
        with _quota_lock:
            st = _quota_get()
            changed = False
            pref = old_rel + "/"
            for ent in st["clients"].values():
                for k in [k for k in ent["files"] if k == old_rel or k.startswith(pref)]:
                    v = ent["files"].pop(k)
                    ent["files"][new_rel + k[len(old_rel):]] = v
                    changed = True
            if changed:
                _quota_save(st)
    except Exception as e:
        print("[QUOTA] move failed:", e)

def login_required(view_func):
    @wraps(view_func)
    def wrapped(*args, **kwargs):
        if not is_logged_in():
            if request.path.startswith("/api/") or request.method == "POST":
                return jsonify({"ok": False, "msg": "Not logged in"}), 403
            return redirect("/")
        return view_func(*args, **kwargs)
    return wrapped

@app.route("/api/quota/device", methods=["GET"])
@login_required
def api_quota_device():
    return jsonify({"ok": True, "device": _quota_device_info(request.args.get("client_id") or None)})


# -----------------------------
# SECURITY: mandatory global Login Page gate
# -----------------------------
# Every route/API in Byte Box is protected by default. Only the Login Page
# itself ("/"), the login endpoints, and logout need to work without a
# session — everything else (File Manager, Settings, Upload/Download,
# Delete/Rename/Mkdir, Search, Clients, Network/Hotspot, Update, Activity
# Log, ...) requires an authenticated session (Admin OR Client). This is
# enforced centrally here so no individual route can accidentally be left
# unprotected.
PUBLIC_PATHS = {
    "/",            # decides itself whether to show the Login Page or the app
    "/login",       # admin/device login endpoint
    "/logout",
    "/client_login",   # client login endpoint (kept separate from admin login)
    "/client_logout",
    "/api/client_status",  # lets the login page silently detect a client session
}

@app.before_request
def _enforce_global_authentication():
    path = request.path
    if path in PUBLIC_PATHS:
        return None
    # Guest endpoints enforce their own checks (enabled flag, guest folder,
    # guest-only permissions) via @guest_gate; they never reach admin routes.
    if path.startswith("/guest/"):
        return None
    if is_authenticated():
        if session.get("client_id") is not None and not path.startswith("/api/client_auth"):
            _touch_presence()
        return None
    # Not logged in (neither Admin nor Client): never leak data or files.
    if path.startswith("/api/") or request.method != "GET":
        return jsonify({"ok": False, "msg": "Unauthorized. Please log in."}), 401
    # Direct browser navigation to an internal URL (e.g. /activity_log):
    # bounce to the Login Page, remembering where the user wanted to go.
    return redirect("/?next=" + request.path)

# -----------------------------
# Flask Routes
# -----------------------------

# ===== OTA-BEGIN ============================================================
# =============================================================================
# OTA UPDATE — multi-file, per-device, with backup + automatic rollback
# =============================================================================
# How it works
#   For every module in UPDATE_MODULES the device looks on UPDATE_BASE_URL for a
#   file named  <module><sn>.py  (sn = DEVICE_SN in lower-case). For SN "BB1005":
#
#       appbb1005.py   assistantbb1005.py   pwabb1005.py
#       videocallbb1005.py   extrabb1005.py
#
#   A file that exists there is "for this device". It replaces <module>.py that
#   sits next to app.py — but ONLY if its content differs from what is installed
#   (sha256). So the files can stay on GitHub forever: no repeat updates and no
#   reboot loops. Put only the files you actually want to change.
#   (Legacy: "BB1005.py" is still accepted as app.py when appbb1005.py is absent.)
#
# Safety
#   * everything is downloaded and checked first; nothing is touched if any
#     file fails (size, UTF-8, Python syntax, required symbols, signature)
#   * the old files are backed up before the first replace
#   * the update runs ONLY when the user presses "Check for Update" — never by itself
#   * after the reboot the new code must stay alive UPDATE_CONFIRM_SECONDS. If a
#     module fails to load, or the app keeps crashing, the guard at the top of this
#     file restores the backup, remembers the bad file (so it is not downloaded
#     again) and restarts the app with the old code
DEVICE_SN = "BB1005"
UPDATE_BASE_URL = "https://raw.githubusercontent.com/msh7899/storge/refs/heads/main/"
UPDATE_MODULES = ("app", "assistant", "pwa", "videocall", "chat", "extra")
UPDATE_REQUIRED_SYMBOLS = {
    "app": ("Flask(", "api_check_update", "run_ota_update", "_update_confirm_boot", "_ota_boot_guard"),
    "assistant": ("def init_assistant",),
    "pwa": ("def init_pwa",),
    "videocall": ("def init_videocall",),
    "chat": ("def init_chat",),
    "extra": ("verify_serial",),
}
UPDATE_CONFIRM_SECONDS = 60     # new code must run this long to be considered healthy
UPDATE_MIN_BYTES = 200
UPDATE_MAX_BYTES = 8 * 1024 * 1024

CODE_DIR = os.path.dirname(os.path.abspath(__file__))
UPDATE_DIR = _OTA_DIR
UPDATE_BACKUP_DIR = os.path.join(UPDATE_DIR, "backup")
_update_lock = threading.Lock()


class UpdateError(Exception):
    pass


def _sha256(data):
    return hashlib.sha256(data).hexdigest()


_update_state_load = _ota_state_load
_update_state_save = _ota_state_save


def _update_fetch(name):
    """Download <UPDATE_BASE_URL><name>. Returns bytes, or None when the file
    does not exist (HTTP 404). Any other problem raises UpdateError."""
    import urllib.error
    req = urllib.request.Request(UPDATE_BASE_URL + name,
                                 headers={"User-Agent": "eleXify-updater", "Cache-Control": "no-cache"})
    try:
        with urllib.request.urlopen(req, timeout=30) as resp:
            if resp.status != 200:
                raise UpdateError(f"{name}: server returned HTTP {resp.status}")
            data = resp.read(UPDATE_MAX_BYTES + 1)
    except UpdateError:
        raise
    except urllib.error.HTTPError as e:
        if e.code == 404:
            return None
        raise UpdateError(f"{name}: server returned HTTP {e.code}")
    except Exception as e:
        raise UpdateError(f"Cannot reach the update server: {e}")
    if len(data) > UPDATE_MAX_BYTES:
        raise UpdateError(f"{name}: file is too large")
    return data


def _update_validate(module, content):
    if len(content) < UPDATE_MIN_BYTES:
        raise UpdateError(f"{module}: downloaded file is too small")
    try:
        text = content.decode("utf-8")
        compile(text, f"{module}.py", "exec", dont_inherit=True)
    except SyntaxError as e:
        raise UpdateError(f"{module}: Python syntax error at line {e.lineno}")
    except Exception as e:
        raise UpdateError(f"{module}: file is not valid Python ({type(e).__name__})")
    for sym in UPDATE_REQUIRED_SYMBOLS.get(module, ()):
        if sym not in text:
            raise UpdateError(f"{module}: required element '{sym}' is missing")


def run_ota_update():
    """Check the update server and install whatever is there for this device.
    Returns {"updated": bool, "files": [...], "msg": str}. Raises UpdateError."""
    state = _update_state_load()
    if state.get("pending"):
        raise UpdateError("The previous update is still being verified. Try again in a minute.")
    bad = set(state.get("bad_hashes", []))
    sn = DEVICE_SN.lower()

    staged, current, skipped = {}, [], []
    for module in UPDATE_MODULES:
        names = [f"{module}{sn}.py"]
        if module == "app":
            names.append(f"{DEVICE_SN.upper()}.py")          # legacy single-file name
        content = remote_name = None
        for n in names:
            content = _update_fetch(n)
            if content is not None:
                remote_name = n
                break
        if content is None:
            continue                                         # nothing for this module
        new_sha = _sha256(content)
        local = os.path.join(CODE_DIR, f"{module}.py")
        try:
            with open(local, "rb") as f:
                old_sha = _sha256(f.read())
        except FileNotFoundError:
            old_sha = None
        if new_sha == old_sha:
            current.append(module)
            continue
        if new_sha in bad:
            skipped.append(module)                           # failed on this device before
            continue
        staged[module] = {"content": content, "sha": new_sha, "remote": remote_name}

    # --- verify everything BEFORE touching any file ---
    for module, info in staged.items():
        _update_validate(module, info["content"])

    if not staged:
        note = "Already up to date" if (current or not skipped) else "No new update for this device"
        if skipped:
            note += " (skipped a version that failed earlier: " + ", ".join(skipped) + ")"
        return {"updated": False, "files": [], "msg": note}

    # --- backup, mark pending, replace ---
    os.makedirs(UPDATE_BACKUP_DIR, exist_ok=True)
    for fn in os.listdir(UPDATE_BACKUP_DIR):
        try:
            os.remove(os.path.join(UPDATE_BACKUP_DIR, fn))
        except OSError:
            pass
    files = {}
    for module, info in staged.items():
        local = os.path.join(CODE_DIR, f"{module}.py")
        had = os.path.exists(local)
        if had:
            shutil.copy2(local, os.path.join(UPDATE_BACKUP_DIR, f"{module}.py"))
        files[module] = {"had": had, "new_sha": info["sha"]}
    pending = {"files": files, "code_dir": CODE_DIR, "backup_dir": UPDATE_BACKUP_DIR,
               "attempts": 0, "time": int(time.time())}
    state["pending"] = pending
    _update_state_save(state)

    try:
        for module, info in staged.items():
            local = os.path.join(CODE_DIR, f"{module}.py")
            fd, tmp = tempfile.mkstemp(prefix=f".{module}_upd_", dir=CODE_DIR)
            with os.fdopen(fd, "wb") as f:
                f.write(info["content"])
                f.flush()
                os.fsync(f.fileno())
            if files[module]["had"]:
                shutil.copymode(local, tmp)
            else:
                os.chmod(tmp, 0o644)
            os.replace(tmp, local)
    except Exception as e:
        _ota_restore_files(pending)
        state.pop("pending", None)
        _update_state_save(state)
        raise UpdateError(f"Failed to install update: {e}")

    return {"updated": True, "files": sorted(staged), "msg": "Update applied — restarting"}


def _update_confirm_boot():
    """Call once at startup. If an update is waiting for confirmation, mark it
    healthy after UPDATE_CONFIRM_SECONDS of uptime (a crash before that leaves
    it pending, and the guard at the top of this file rolls it back)."""
    st = _update_state_load()
    if not st.get("pending"):
        return

    def _confirm():
        time.sleep(UPDATE_CONFIRM_SECONDS)
        s = _update_state_load()
        p = s.pop("pending", None)
        if p:
            s["last_update"] = {"files": sorted((p.get("files") or {}).keys()), "time": int(time.time())}
            try:
                _update_state_save(s)
                print("[UPDATE] new version confirmed healthy")
            except Exception as e:
                print("[UPDATE] could not save confirmation:", e)

    threading.Thread(target=_confirm, daemon=True).start()
# ===== OTA-END ==============================================================


@app.route("/api/check_update", methods=["POST"])
def api_check_update():
    if not is_logged_in():
        return jsonify({"ok": False, "msg": "Not logged in"}), 403
    data = request.get_json(force=True)
    ssid = data.get("ssid", "").strip()
    psk = data.get("psk", "").strip()

    if not _update_lock.acquire(blocking=False):
        return jsonify({"ok": False, "msg": "An update check is already running"}), 409
    try:
        try:
            down_ok, down_out = bring_down_hotspot()
        except Exception as e:
            down_ok, down_out = False, str(e)

        connected = False
        if ssid:
            ok, out = connect_to_wifi(ssid, psk)
            if ok:
                connected = True
                try:
                    led.on()
                    time.sleep(0.5)
                    led.off()
                except Exception:
                    pass
            else:
                try:
                    for _ in range(3):
                        led.on(); time.sleep(0.5)
                        led.off(); time.sleep(0.5)
                except Exception:
                    pass

        def _restore_network():
            """Undo what the update attempt changed: back to the saved network mode
            (hotspot or Wi-Fi), so the user never loses access to the device."""
            try:
                ok_net, out_net = apply_network_mode_from_settings()
                print(f"[NET] restored after update check: ok={ok_net} info={out_net}")
            except Exception as e:
                print("[NET] restore after update check failed:", e)

        def _blink_done():
            try:
                for _ in range(4):
                    try:
                        led.on()
                    except Exception:
                        pass
                    time.sleep(0.5)
                    try:
                        led.off()
                    except Exception:
                        pass
                    time.sleep(0.3)
            except Exception:
                pass

        try:
            result = run_ota_update()
        except UpdateError as e:
            msg = str(e)
            print("[UPDATE] failed:", msg)
            if connected:
                _blink_done()
            _restore_network()
            return jsonify({"ok": False, "msg": msg}), 502
        except Exception as e:
            print("[UPDATE] unexpected error:", repr(e))
            _restore_network()
            return jsonify({"ok": False, "msg": f"Unexpected update error: {e}"}), 500

        if not result["updated"]:
            if connected:
                _blink_done()
            _restore_network()
            return jsonify({"ok": True, "updated": False, "msg": result["msg"], "files": []})

        def _restart():
            time.sleep(2.0)
            try:
                os.system("sudo reboot")
            except Exception as e:
                print("[UPDATE] reboot failed:", e)

        threading.Thread(target=_restart, daemon=True).start()
        print("[UPDATE] installed:", ", ".join(result["files"]))
        return jsonify({"ok": True, "updated": True, "msg": result["msg"], "files": result["files"],
                        "hotspot_down": down_out, "wifi_connected": connected})
    finally:
        _update_lock.release()

@app.route("/api/multi_download", methods=["POST"])
def api_multi_download():
    settings = get_effective_settings()
    if not settings.get("allow_download", True):
        return jsonify({"ok": False, "msg": "Download disabled by settings"}), 403
    mount_root = get_effective_mount_root()
    if not mount_root:
        return jsonify({"ok": False, "msg": "No USB mounted"}), 400
    data = request.get_json(force=True)
    items = data.get("items", [])
    path = data.get("path", "/")
    if not items:
        return jsonify({"ok": False, "msg": "No items selected"}), 400
    try:
        base_dir = safe_join_mount(mount_root, path)
        memory_file = io.BytesIO()
        with zipfile.ZipFile(memory_file, 'w', zipfile.ZIP_DEFLATED) as zf:
            for item in items:
                try:
                    item_path = safe_join_mount(base_dir, item)
                    if os.path.isfile(item_path):
                        if os.path.exists(item_path + ".progress") or item_path.endswith(UPLOAD_FILE_SUFFIX):
                            continue
                        arcname = os.path.basename(item_path)
                        zf.write(item_path, arcname)
                    elif os.path.isdir(item_path):
                        for root, dirs, files in os.walk(item_path):
                            for file in files:
                                file_path = os.path.join(root, file)
                                if os.path.exists(file_path + ".progress") or file.endswith(UPLOAD_FILE_SUFFIX):
                                    continue
                                rel_path = os.path.relpath(file_path, base_dir)
                                zf.write(file_path, rel_path)
                except Exception as e:
                    print(f"[ZIP] Error adding {item}: {e}")
                    continue
        memory_file.seek(0)
        try:
            log_activity("download_zip", f"{path} :: " + ", ".join(items))
        except Exception:
            pass
        return Response(
            memory_file,
            mimetype='application/zip',
            headers={'Content-Disposition': 'attachment; filename=selected_files.zip'}
        )
    except ValueError as e:
        return jsonify({"ok": False, "msg": f"Invalid path: {e}"}), 400
    except Exception as e:
        return jsonify({"ok": False, "msg": f"Failed to create zip: {e}"}), 500

@app.route("/login", methods=["POST"])
def login():
    ip = _client_ip()
    locked, retry_after = _is_locked_out(ip)
    if locked:
        return jsonify({"ok": False, "msg": f"Too many failed attempts. Try again in {retry_after}s."}), 429
    data = request.form
    user = data.get("username", "")
    pwd = data.get("password", "")
    if check_login(user, pwd):
        _clear_failed_login(ip)
        s = load_settings()
        session.clear()
        session["logged_in"] = True
        session["auth_version"] = s.get("admin_auth_version", DEFAULT_ADMIN_AUTH_VERSION)
        session.permanent = True
        return jsonify({"ok": True})
    _register_failed_login(ip)
    return jsonify({"ok": False, "msg": "Invalid credentials"}), 403

@app.route("/logout")
def logout():
    session.clear()
    return redirect("/")

# -----------------------------
# Client Login/Logout Routes
# -----------------------------
@app.route("/client_login", methods=["POST"])
def client_login():
    # Lock key = real client IP (so users coming through the VPS are not all
    # counted as one address). Same limits as the admin login.
    ip = _real_client_ip()
    locked, retry_after = _client_is_locked_out(ip)
    if locked:
        return jsonify({"ok": False, "locked": True, "retry_after": retry_after,
                        "msg": f"Too many failed attempts. Try again in {retry_after}s."}), 429
    data = request.get_json(force=True, silent=True) or {}
    username = str(data.get("username", "")).strip()
    password = str(data.get("password", ""))
    if not username or not password:
        return jsonify({"ok": False, "msg": "Missing credentials"}), 400
    cid, client_data = authenticate_client(username, password)
    if not cid:
        left = _client_register_failed_login(ip)
        try:
            log_activity("client_login_failed", f"user='{username[:40]}' via {_connection_type()}",
                         username=username[:40], ip=ip)
        except Exception:
            pass
        if left <= 0:
            try:
                log_activity("client_login_locked", f"{_CLIENT_LOGIN_LOCKOUT_SECONDS}s", username=username[:40], ip=ip)
            except Exception:
                pass
            return jsonify({"ok": False, "locked": True, "retry_after": _CLIENT_LOGIN_LOCKOUT_SECONDS,
                            "msg": f"Too many failed attempts. Try again in {_CLIENT_LOGIN_LOCKOUT_SECONDS}s."}), 429
        return jsonify({"ok": False, "attempts_left": left, "msg": "Invalid credentials"}), 403
    _client_clear_failed_login(ip)
    # Clear any existing session to avoid conflicts
    session.clear()
    session["client_id"] = cid
    session.permanent = True
    session.modified = True
    _touch_presence()
    return jsonify({"ok": True, "client_id": cid})

@app.route("/client_logout", methods=["POST"])
def client_logout():
    _drop_presence_for_current_session()
    session.clear()
    return jsonify({"ok": True})

@app.route("/api/client_heartbeat", methods=["POST"])
def api_client_heartbeat():
    """Called every ~20 s by the page of a logged-in client."""
    if not is_client_logged_in():
        return jsonify({"ok": False, "logged_in": False}), 200
    _touch_presence()
    return jsonify({"ok": True, "logged_in": True, "conn": _connection_type()})

@app.route("/api/client_status", methods=["GET"])
def api_client_status():
    if not is_client_logged_in():
        return jsonify({"logged_in": False})

    cid = get_current_client_id()
    client_data = get_client_by_id(cid)
    return jsonify({"logged_in": True, "username": client_data.get("username", "")})

# -----------------------------
# Client Management API (admin only)
# -----------------------------
# NOTE: In addition to the salted password hash used for actual login
# verification, the plaintext password is also stored under "password" so
# the admin can see/manage it in the Clients tab (per product requirement).
@app.route("/api/client_auth", methods=["GET"])
@login_required
def api_get_client_auth():
    auth = get_client_auth()
    clients = []
    for cid, data in auth.items():
        folders = get_client_root_folders(data)
        clients.append({
            "id": cid,
            "username": data.get("username", ""),
            "permissions": data.get("permissions", {}),
            "tasks": data.get("tasks", []),
            "root_folders": folders,
            # Kept for backward compatibility with older frontends/tools
            # that only know about a single restricted folder.
            "root_folder": folders[0] if folders else "",
            "presence": _presence_summary(cid),
            "quota": _quota_client_info(cid),
        })
    return jsonify({"ok": True, "clients": clients, "device": _quota_device_info()})

def _resolve_client_root_folder(raw_folder):
    """
    Shared helper for create/update: validates a client's requested root
    folder and, when the USB drive is currently mounted, also verifies the
    folder actually exists on it. Returns (ok, normalized_or_error_msg).
    SECURITY: rejecting unknown/invalid folders here (instead of silently
    falling back to "no restriction") prevents an admin typo from
    accidentally granting a client full access to the drive.
    Kept for backward compatibility (single-folder callers); new code
    should use _resolve_client_root_folders below.
    """
    try:
        folder = normalize_client_root_folder(raw_folder)
    except ValueError:
        return False, "Invalid folder path"
    if folder and current_mount:
        try:
            abs_folder = safe_join_mount(current_mount, folder)
        except ValueError:
            return False, "Invalid folder path"
        if not os.path.isdir(abs_folder):
            return False, "Selected folder does not exist on the USB drive"
    return True, folder

def _resolve_client_root_folders(raw_folders):
    """
    Shared helper for create/update: validates a client's requested list
    of restricted root folders and, when the USB drive is currently
    mounted, also verifies each folder actually exists on it. Returns
    (ok, normalized_list_or_error_msg). SECURITY: same rationale as
    _resolve_client_root_folder - rejecting unknown/invalid folders here
    (instead of silently dropping them) prevents an admin typo from
    accidentally granting a client broader/narrower access than intended.
    """
    try:
        folders = normalize_client_root_folders(raw_folders)
    except ValueError:
        return False, "Invalid folder path"
    if current_mount:
        for folder in folders:
            try:
                abs_folder = safe_join_mount(current_mount, folder)
            except ValueError:
                return False, "Invalid folder path"
            if not os.path.isdir(abs_folder):
                return False, f"Selected folder does not exist on the USB drive: {folder}"
    return True, folders

@app.route("/api/client_auth", methods=["POST"])
@login_required
def api_create_client():
    data = request.get_json(force=True)
    username = data.get("username", "").strip()
    password = data.get("password", "")
    if not username or not password:
        return jsonify({"ok": False, "msg": "Username and password required"}), 400
    auth = get_client_auth()
    # Check duplicate username (case-insensitive)
    for cid, existing in auth.items():
        if existing.get("username", "").lower() == username.lower():
            return jsonify({"ok": False, "msg": "Username already exists"}), 400
    # Accept either the new "root_folders" list, or the legacy single
    # "root_folder" string (wrapped into a one-item list) for backward
    # compatibility with older frontends/API callers.
    raw_folders = data.get("root_folders")
    if raw_folders is None:
        single = data.get("root_folder", "")
        raw_folders = [single] if single else []
    ok, folders_or_msg = _resolve_client_root_folders(raw_folders)
    if not ok:
        return jsonify({"ok": False, "msg": folders_or_msg}), 400
    q_present = "quota_mb" in data
    q_bytes = None
    if q_present:
        ok, q_res = _quota_parse_mb(data.get("quota_mb"), None)
        if not ok:
            return jsonify({"ok": False, "msg": q_res}), 400
        q_bytes = q_res
    cid = secrets.token_hex(8)
    password_hash = generate_password_hash(password)
    auth[cid] = {
        "username": username,
        "password_hash": password_hash,
        "permissions": data.get("permissions", {}),
        "tasks": data.get("tasks", []),
        "root_folders": folders_or_msg,
        # Kept in sync for backward compatibility with older frontends.
        "root_folder": folders_or_msg[0] if folders_or_msg else ""
    }
    if not save_client_auth(auth):
        return jsonify({"ok": False, "msg": "Failed to save"}), 500
    if q_present and q_bytes:
        try:
            _quota_apply(cid, q_bytes, username)
        except Exception as e:
            return jsonify({"ok": True, "client_id": cid, "warning": f"Client created, but quota was not set: {e}"})
    return jsonify({"ok": True, "client_id": cid})

@app.route("/api/client_auth/<client_id>", methods=["GET"])
@login_required
def api_get_client(client_id):
    data = get_client_by_id(client_id)
    if not data:
        return jsonify({"ok": False, "msg": "Not found"}), 404
    folders = get_client_root_folders(data)
    return jsonify({
        "ok": True,
        "client": {
            "id": client_id,
            "username": data.get("username", ""),
            "permissions": data.get("permissions", {}),
            "tasks": data.get("tasks", []),
            "root_folders": folders,
            # Kept for backward compatibility with older frontends/tools.
            "root_folder": folders[0] if folders else "",
            "quota": _quota_client_info(client_id),
        },
        "device": _quota_device_info(client_id),
    })

@app.route("/api/client_auth/<client_id>", methods=["PUT"])
@login_required
def api_update_client(client_id):
    data = request.get_json(force=True)
    auth = get_client_auth()
    if client_id not in auth:
        return jsonify({"ok": False, "msg": "Not found"}), 404
    client = auth[client_id]
    q_present = "quota_mb" in data
    q_bytes = None
    if q_present:
        ok, q_res = _quota_parse_mb(data.get("quota_mb"), client_id)
        if not ok:
            return jsonify({"ok": False, "msg": q_res}), 400
        q_bytes = q_res
    # Update username if provided and not conflicting
    new_username = data.get("username", "").strip()
    if new_username:
        for cid, existing in auth.items():
            if cid != client_id and existing.get("username", "").lower() == new_username.lower():
                return jsonify({"ok": False, "msg": "Username already exists"}), 400
        client["username"] = new_username
    # Update password if provided
    if data.get("password"):
        client["password_hash"] = generate_password_hash(data["password"])
    client.pop("password", None)
    # Update permissions
    if "permissions" in data:
        client["permissions"] = data["permissions"]
    # Update tasks
    if "tasks" in data:
        client["tasks"] = data["tasks"]
    # Update restricted root folders (empty list = unrestricted, the
    # default). Accepts either the new "root_folders" list, or the legacy
    # single "root_folder" string, for backward compatibility.
    if "root_folders" in data or "root_folder" in data:
        raw_folders = data.get("root_folders")
        if raw_folders is None:
            single = data.get("root_folder", "")
            raw_folders = [single] if single else []
        ok, folders_or_msg = _resolve_client_root_folders(raw_folders)
        if not ok:
            return jsonify({"ok": False, "msg": folders_or_msg}), 400
        client["root_folders"] = folders_or_msg
        # Kept in sync for backward compatibility with older frontends.
        client["root_folder"] = folders_or_msg[0] if folders_or_msg else ""
        # The client's folder set changed: drop any cached multi-folder
        # virtual root so it gets rebuilt from scratch on next access
        # instead of possibly showing a stale/removed folder for a moment.
        _cleanup_client_virtual_root(client_id)
    auth[client_id] = client
    if not save_client_auth(auth):
        return jsonify({"ok": False, "msg": "Failed to save"}), 500
    if q_present:
        try:
            _quota_apply(client_id, q_bytes, client.get("username", ""))
        except Exception as e:
            return jsonify({"ok": False, "msg": f"Client saved, but quota was not set: {e}"}), 400
    return jsonify({"ok": True})

@app.route("/api/client_auth/<client_id>", methods=["DELETE"])
@login_required
def api_delete_client(client_id):
    auth = get_client_auth()
    if client_id not in auth:
        return jsonify({"ok": False, "msg": "Not found"}), 404
    del auth[client_id]
    if not save_client_auth(auth):
        return jsonify({"ok": False, "msg": "Failed to save"}), 500
    _cleanup_client_virtual_root(client_id)
    _tm_unassign_client(client_id)
    _quota_remove_client(client_id)
    return jsonify({"ok": True})

# -----------------------------
# Settings persistence helpers
# -----------------------------
def load_settings():
    try:
        if os.path.exists(SETTINGS_FILE):
            with open(SETTINGS_FILE, "r", encoding="utf-8") as f:
                s = json.load(f)
                for k, v in DEFAULT_SETTINGS.items():
                    if k not in s:
                        s[k] = v
                if "client_auth" not in s or not isinstance(s.get("client_auth"), dict):
                    s["client_auth"] = {}
                # SECURITY: migrate any legacy plaintext admin password
                # (from an older version of this file) to a proper hash and
                # remove the plaintext value from disk. This never repeats
                # the hashing logic — it reuses the same generate_password_hash
                # used everywhere else, and only runs once per upgrade.
                if "admin_pass" in s:
                    legacy_pass = s.pop("admin_pass")
                    if legacy_pass and not s.get("admin_pass_hash"):
                        s["admin_pass_hash"] = generate_password_hash(str(legacy_pass))
                    if not s.get("admin_auth_version"):
                        s["admin_auth_version"] = secrets.token_hex(8)
                    try:
                        save_settings(s)
                    except Exception:
                        pass
                if not s.get("admin_pass_hash"):
                    s["admin_pass_hash"] = DEFAULT_ADMIN_PASSWORD_HASH
                if not s.get("admin_auth_version"):
                    s["admin_auth_version"] = DEFAULT_ADMIN_AUTH_VERSION
                return s
    except Exception:
        pass
    d = DEFAULT_SETTINGS.copy()
    d["client_auth"] = {}
    return d

def save_settings(s):
    with settings_lock:
        try:
            os.makedirs(os.path.dirname(SETTINGS_FILE), exist_ok=True)
            fd, tmp_path = tempfile.mkstemp(dir=os.path.dirname(SETTINGS_FILE), prefix="settings_", suffix=".json")
            os.close(fd)
            with open(tmp_path, "w", encoding="utf-8") as f:
                json.dump(s, f, indent=2)
            os.replace(tmp_path, SETTINGS_FILE)
            try:
                os.chmod(SETTINGS_FILE, 0o600)
            except Exception:
                pass
            return True
        except Exception as e:
            print("[WARN] Failed to save settings:", e)
            return False

# -----------------------------
# Per-client permission overrides
# -----------------------------
PERMISSION_KEYS = [
    "allow_delete", "allow_rename", "allow_upload", "allow_download",
    "allow_mkdir", "allow_multiselect", "allow_search",
    "allow_show_files_when_download_disabled"
]


# -----------------------------
# Activity Log
# -----------------------------
ACTIVITY_LOG_FILE = os.path.join(SETTINGS_DIR, "activity_log.json")
MAX_ACTIVITY_LOG_ENTRIES = 1000
_activity_log_lock = threading.Lock()

def _read_activity_log_unlocked():
    try:
        if os.path.exists(ACTIVITY_LOG_FILE):
            with open(ACTIVITY_LOG_FILE, "r", encoding="utf-8") as f:
                data = json.load(f)
                if isinstance(data, list):
                    return data
    except Exception as e:
        print("[ACTLOG] Failed to read activity log:", e)
    return []

def log_activity(action, path="", username=None, ip=None):
    """
    Record an activity log entry, identified by the connected client's
    username (from the client-login system in Settings > Clients) rather
    than by IP/MAC. If no client is logged in, the entry is attributed to
    'Guest' but still carries the requester's IP for reference.
    """
    try:
        if ip is None:
            try:
                ip = _client_ip()
            except Exception:
                ip = ""
        if username is None and is_guest_request():
            username = "Guest"
        if username is None:
            username = ""
            try:
                client_id = get_current_client_id()
                if client_id:
                    client_data = get_client_by_id(client_id)
                    if client_data:
                        username = client_data.get("username", "") or ""
            except Exception:
                username = ""
        ts = None
        try:
            client_ts = request.headers.get("X-Client-Time") or request.args.get("client_ts")
            if client_ts:
                ts = float(client_ts) / 1000.0
        except Exception:
            ts = None
        if not ts:
            ts = time.time()
        entry = {
            "ts": ts,
            "time": time.strftime("%Y-%m-%d %H:%M:%S", time.localtime(ts)),
            "username": username or "",
            "ip": ip or "",
            "action": action,
            "path": path or "",
        }
        with _activity_log_lock:
            log = _read_activity_log_unlocked()
            log.append(entry)
            if len(log) > MAX_ACTIVITY_LOG_ENTRIES:
                log = log[-MAX_ACTIVITY_LOG_ENTRIES:]
            try:
                os.makedirs(os.path.dirname(ACTIVITY_LOG_FILE), exist_ok=True)
                with open(ACTIVITY_LOG_FILE, "w", encoding="utf-8") as f:
                    json.dump(log, f, indent=2)
                try:
                    os.chmod(ACTIVITY_LOG_FILE, 0o600)
                except Exception:
                    pass
            except Exception as e:
                print("[ACTLOG] Failed to save activity log:", e)
    except Exception as e:
        print("[ACTLOG] log_activity failed:", e)

def get_activity_log():
    with _activity_log_lock:
        log = _read_activity_log_unlocked()
    return list(reversed(log))

def clear_activity_log():
    with _activity_log_lock:
        try:
            if os.path.exists(ACTIVITY_LOG_FILE):
                os.remove(ACTIVITY_LOG_FILE)
            return True
        except Exception as e:
            print("[ACTLOG] Failed to clear activity log:", e)
            return False

def remove_uploaded_marker(abs_path):
    try:
        marker = abs_path + ".uploaded"
        if os.path.exists(marker):
            os.remove(marker)
    except Exception:
        pass

# -----------------------------
# safe path helper
# -----------------------------
def safe_join_mount(mount_root, user_path):
    if user_path is None or user_path == '' or user_path == '/':
        rel = ''
    else:
        rel = user_path.lstrip('/')
    abs_path = os.path.normpath(os.path.join(mount_root, rel))
    mount_abs = os.path.abspath(mount_root)
    abs_path = os.path.abspath(abs_path)
    if os.path.commonpath([mount_abs, abs_path]) != mount_abs:
        raise ValueError("Path escapes mount")
    return abs_path

# -----------------------------
# Per-client folder restriction (admin can confine a client to a subfolder)
# -----------------------------
def normalize_client_root_folder(folder):
    """
    Normalize/validate a per-client restricted folder, given as a path
    relative to the USB mount root (e.g. "Photos/2024"). Returns '' when
    the client should keep unrestricted access to the whole USB drive
    (the historical/default behavior, used when the admin hasn't picked a
    folder for this client). Raises ValueError for anything that looks
    like it is trying to escape the mount root (parent references,
    absolute paths on another drive, etc.) so such a value is never saved
    or used.
    """
    if folder is None:
        return ''
    folder = str(folder).strip().replace('\\', '/')
    if folder in ('', '/', '.'):
        return ''
    norm = os.path.normpath(folder).replace('\\', '/').strip('/')
    if norm in ('', '.'):
        return ''
    for part in norm.split('/'):
        if part in ('', '.', '..'):
            raise ValueError("Invalid folder path")
    return norm

def normalize_client_root_folders(folders):
    """
    Normalize/validate a per-client list of restricted folders. Accepts a
    list of paths (each relative to the USB mount root, e.g. "Photos/2024"),
    a single string (kept for backward compatibility with the old
    single-folder schema), or None/empty. Returns a de-duplicated list of
    normalized folder strings, in the order first given, dropping any
    empty entries (an empty entry historically meant "no restriction", so
    it never belongs inside the list itself - an empty LIST is what means
    "unrestricted" now). Raises ValueError if any entry looks like it is
    trying to escape the mount root, exactly like normalize_client_root_folder.
    """
    if folders is None:
        return []
    if isinstance(folders, str):
        folders = [folders]
    normalized = []
    seen = set()
    for raw in folders:
        folder = normalize_client_root_folder(raw)
        if not folder or folder in seen:
            continue
        seen.add(folder)
        normalized.append(folder)
    return normalized

def get_client_root_folders(client_data):
    """
    Returns the list of relative root folders assigned to a client
    (normalized), transparently supporting both the current multi-folder
    schema ("root_folders": [...]) and the legacy single-folder schema
    ("root_folder": "...") so client_auth.json entries saved by older
    versions keep working unchanged after upgrading. An empty list means
    "no restriction" (full USB access), same as before.
    """
    if not client_data:
        return []
    raw = client_data.get("root_folders")
    if raw is None:
        legacy = client_data.get("root_folder")
        raw = [legacy] if legacy else []
    try:
        return normalize_client_root_folders(raw)
    except ValueError:
        return []

# -----------------------------
# Per-client MULTI-folder virtual root
# -----------------------------
# When a client is restricted to more than one folder, the rest of the app
# (list/upload/download/delete/rename/search/mkdir - all written around a
# single `mount_root`) keeps working completely unmodified: we build a
# small directory of symlinks (one per assigned folder) and hand that back
# as the client's `mount_root`. Each assigned folder then simply shows up
# as one top-level entry to that client, exactly like a tiny virtual drive.
CLIENT_VIRTUAL_ROOTS_DIR = os.path.join(SETTINGS_DIR, "client_roots")

def is_client_virtual_root(mount_root):
    """True when `mount_root` is one of our per-client multi-folder virtual
    root directories (see _build_client_virtual_root) rather than a real
    directory that lives on the mounted USB drive itself."""
    if not mount_root:
        return False
    try:
        return os.path.dirname(os.path.normpath(mount_root)) == os.path.normpath(CLIENT_VIRTUAL_ROOTS_DIR)
    except Exception:
        return False

def guard_virtual_root_write(mount_root, container_dir):
    """
    SAFETY: a multi-folder client's `mount_root` is a synthetic directory
    of symlinks (see _build_client_virtual_root), rebuilt fresh on every
    request and NOT itself part of the USB drive. Writing a brand new
    file/folder directly inside it (instead of inside one of the already
    assigned folders it links to) would silently store real data on the
    device's own filesystem instead of the USB drive - and that data would
    then be wiped the next time the virtual root is rebuilt. This checks
    that `container_dir` (the directory a route is about to write/create
    something inside) is either the real USB drive (non-restricted /
    single-folder client, unchanged behavior) or sits inside one of the
    already-linked folders of a multi-folder client's virtual root.
    Returns True if the write may proceed, False if it must be rejected.
    """
    if not is_client_virtual_root(mount_root):
        return True
    try:
        mount_root_norm = os.path.normpath(mount_root)
        container_norm = os.path.normpath(container_dir)
        if container_norm == mount_root_norm:
            return False
        rel = os.path.relpath(container_norm, mount_root_norm)
        if rel.startswith('..'):
            return False
        top = rel.split(os.sep)[0]
        return os.path.islink(os.path.join(mount_root_norm, top))
    except Exception:
        return False

def _cleanup_client_virtual_root(client_id):
    """Removes a client's cached multi-folder virtual root directory, if
    any (called when the client is deleted, or its folders are changed)."""
    try:
        vdir = os.path.join(CLIENT_VIRTUAL_ROOTS_DIR, client_id)
        if os.path.islink(vdir):
            os.unlink(vdir)
        elif os.path.isdir(vdir):
            shutil.rmtree(vdir, ignore_errors=True)
    except Exception:
        pass

def _build_client_virtual_root(client_id, abs_folders):
    """
    Builds (or refreshes) the symlink directory described above for a
    multi-folder-restricted client and returns its absolute path (or None
    on failure). Rebuilt on every call (never cached) so a folder that's
    added, removed or renamed by the admin - or a USB drive that gets
    swapped out - is always reflected immediately, exactly like the
    single-folder restriction already did.
    """
    vdir = os.path.join(CLIENT_VIRTUAL_ROOTS_DIR, client_id)
    try:
        os.makedirs(CLIENT_VIRTUAL_ROOTS_DIR, exist_ok=True)
        if os.path.islink(vdir):
            os.unlink(vdir)
        os.makedirs(vdir, exist_ok=True)
        # Work out the (deduplicated) display name for every assigned
        # folder first, so we know exactly which symlink names should
        # exist before touching the directory.
        used_names = {}
        wanted = []  # list of (name, abs_folder)
        for abs_folder in abs_folders:
            base = os.path.basename(abs_folder.rstrip('/')) or 'folder'
            name = base
            i = 2
            while name in used_names and used_names[name] != abs_folder:
                name = f"{base} ({i})"
                i += 1
            used_names[name] = abs_folder
            wanted.append((name, abs_folder))
        wanted_names = {name for name, _ in wanted}
        # Drop any leftover symlink from a previous folder set.
        try:
            for existing in os.listdir(vdir):
                if existing in wanted_names:
                    continue
                p = os.path.join(vdir, existing)
                try:
                    if os.path.islink(p) or os.path.isfile(p):
                        os.unlink(p)
                    else:
                        shutil.rmtree(p, ignore_errors=True)
                except Exception:
                    pass
        except Exception:
            pass
        # Create/refresh a symlink for every currently assigned folder.
        for name, abs_folder in wanted:
            link_path = os.path.join(vdir, name)
            try:
                if os.path.islink(link_path):
                    if os.readlink(link_path) != abs_folder:
                        os.unlink(link_path)
                        os.symlink(abs_folder, link_path)
                elif not os.path.exists(link_path):
                    os.symlink(abs_folder, link_path)
            except Exception:
                continue
        return vdir
    except Exception:
        return None

def get_effective_mount_root():
    """
    Returns the absolute directory the CURRENT session is allowed to
    browse/upload/download/delete/rename/mkdir under.

    - No USB mounted -> None (every file route already handles "no mount"
      the same way it always did).
    - Admin/device session, or a client with no folder restriction
      configured -> exactly `current_mount` (unrestricted, unchanged
      behavior).
    - A client restricted by the admin to a SINGLE folder -> that folder's
      absolute path directly, exactly like before (the client lands
      straight inside that folder; no extra virtual layer involved).
    - A client restricted by the admin to SEVERAL folders -> a small
      virtual directory (see _build_client_virtual_root, rebuilt fresh on
      every call, never cached) containing one symlink per assigned
      folder, so the client's top-level listing shows exactly those
      folders - and nothing else - while every existing route
      (list/upload/download/delete/rename/search/mkdir) keeps working
      completely unmodified against it as `mount_root`.

    In every restricted case, each assigned folder is re-validated (via
    safe_join_mount, on every single call, never cached) against the
    currently mounted USB drive. A folder that no longer exists (drive
    swapped, folder deleted/renamed) is silently dropped instead of ever
    silently widening the client's access back out to the whole drive. If
    NONE of the assigned folders are still valid, this returns None.
    """
    global current_mount
    # Guest (no-login) requests are confined to the admin-selected guest folder.
    if is_guest_request():
        return get_guest_root()
    if not current_mount:
        return None
    # Admin/device sessions are never subject to a client folder
    # restriction, no matter what is stored in client_auth.
    if is_logged_in():
        return current_mount
    client_id = get_current_client_id()
    if not client_id:
        return current_mount
    client_data = get_client_by_id(client_id)
    if not client_data:
        return current_mount
    folders = get_client_root_folders(client_data)
    if not folders:
        return current_mount
    valid_abs_folders = []
    for folder in folders:
        try:
            abs_folder = safe_join_mount(current_mount, folder)
        except ValueError:
            continue
        if os.path.isdir(abs_folder):
            valid_abs_folders.append(abs_folder)
    if not valid_abs_folders:
        return None
    if len(valid_abs_folders) == 1:
        return valid_abs_folders[0]
    return _build_client_virtual_root(client_id, valid_abs_folders)

# -----------------------------
# Guest (no-login) shared folder
# -----------------------------
# Lets the admin pick ONE folder (Settings > Guest) that anybody can open from
# a "Guest Files" tab on the Login Page - without a username or password - to
# upload and/or download files. It is completely separate from the admin and
# client sessions:
#   * everything lives under /guest/* and is the only thing reachable without
#     a session; every other route still goes through the global login gate;
#   * a request is marked "guest mode" (flask.g) only inside @guest_gate, and
#     in that mode get_effective_mount_root() is the guest folder and
#     get_effective_settings() allows ONLY upload/download (delete, rename,
#     mkdir, search ... are always off);
#   * when the feature is disabled (default) every /guest/* endpoint answers
#     403 and the Login Page renders no trace of it.
GUEST_CHUNK_SIZE = 8 * 1024 * 1024   # must stay below CHUNK_SIZE

def _guest_settings():
    """Normalized guest configuration. `enabled` is only True when the admin
    switched it on AND a valid folder is configured."""
    s = load_settings()
    folder = ""
    try:
        folder = normalize_client_root_folder(s.get("guest_folder", ""))
    except ValueError:
        folder = ""
    return {
        "enabled": bool(s.get("guest_enabled", False)) and bool(folder),
        "folder": folder,
        "allow_upload": bool(s.get("guest_allow_upload", False)),
        "allow_download": bool(s.get("guest_allow_download", False)),
    }

def is_guest_request():
    try:
        return bool(getattr(g, "guest_mode", False))
    except RuntimeError:  # outside of an app/request context
        return False

def get_guest_root():
    """Absolute path of the guest folder on the mounted USB drive, or None
    (feature off, no USB, or the folder no longer exists)."""
    cfg = _guest_settings()
    if not cfg["enabled"] or not current_mount:
        return None
    try:
        abs_folder = safe_join_mount(current_mount, cfg["folder"])
    except ValueError:
        return None
    return abs_folder if os.path.isdir(abs_folder) else None

def guest_gate(view_func):
    @wraps(view_func)
    def wrapped(*args, **kwargs):
        if not _guest_settings()["enabled"]:
            return jsonify({"ok": False, "msg": "Guest access is disabled"}), 403
        g.guest_mode = True
        return view_func(*args, **kwargs)
    return wrapped

def _guest_hidden_name(name):
    name = str(name or "")
    return (not name) or name.startswith(".") or name.endswith(".progress") or name.endswith(UPLOAD_FILE_SUFFIX)

def _guest_upload_precheck(check_new_file=False):
    """Extra validation for every guest upload request. Returns an error
    response or None. Guests may only write into folders that ALREADY exist
    inside the guest folder (the upload routes would otherwise create any
    sub-folder they are asked to), never with hidden/temp-looking names, and
    never over an existing file."""
    if request.mimetype in ("multipart/form-data", "application/x-www-form-urlencoded"):
        return jsonify({"ok": False, "msg": "Unsupported request format"}), 400
    root = get_effective_mount_root()
    if not root:
        return jsonify({"ok": False, "msg": "Storage is not available"}), 400
    dirq = request.args.get("dir") or "/"
    try:
        target = safe_join_mount(root, dirq)
    except ValueError:
        return jsonify({"ok": False, "msg": "Invalid dir"}), 400
    if not os.path.isdir(target):
        return jsonify({"ok": False, "msg": "Folder does not exist"}), 404
    filename = os.path.basename(request.args.get("filename") or "")
    if _guest_hidden_name(filename):
        return jsonify({"ok": False, "msg": "Invalid filename"}), 400
    if check_new_file and os.path.exists(os.path.join(target, filename)):
        return jsonify({"ok": False, "msg": "A file with this name already exists"}), 409
    return None

@app.route("/guest/status")
def guest_status():
    cfg = _guest_settings()
    if not cfg["enabled"]:
        return jsonify({"enabled": False})
    return jsonify({
        "enabled": True,
        "mounted": get_guest_root() is not None,
        "folder_name": os.path.basename(cfg["folder"]),
        "allow_upload": cfg["allow_upload"],
        "allow_download": cfg["allow_download"],
        "chunk_size": GUEST_CHUNK_SIZE,
    })

@app.route("/guest/api/list")
@guest_gate
def guest_api_list():
    root = get_effective_mount_root()
    settings = get_effective_settings()
    if not root:
        return jsonify({"ok": True, "mounted": False, "entries": []})
    try:
        target = safe_join_mount(root, request.args.get("dir", "/"))
    except ValueError:
        return jsonify({"ok": False, "msg": "Invalid dir"}), 400
    if not os.path.isdir(target):
        return jsonify({"ok": False, "msg": "Folder not found"}), 404
    entries = []
    try:
        for name in sorted(os.listdir(target), key=lambda x: x.casefold()):
            if _guest_hidden_name(name) or os.path.exists(os.path.join(target, name + ".progress")):
                continue
            path = os.path.join(target, name)
            isdir = os.path.isdir(path)
            size = 0
            if not isdir:
                try:
                    size = os.path.getsize(path)
                except OSError:
                    size = 0
            entries.append({"name": name, "isdir": isdir, "size": size})
    except Exception as e:
        return jsonify({"ok": False, "msg": f"Failed to list: {e}"}), 500
    return jsonify({"ok": True, "mounted": True, "entries": entries, "can_download": bool(settings.get("allow_download"))})

@app.route("/guest/download")
@guest_gate
def guest_download():
    if _guest_hidden_name(os.path.basename(request.args.get("file") or "")):
        return "File not found", 404
    return download_file_query()

@app.route("/guest/api/check_exists")
@guest_gate
def guest_check_exists():
    if not get_effective_settings().get("allow_upload"):
        return jsonify({"ok": False, "msg": "Upload disabled"}), 403
    return api_check_exists()

@app.route("/guest/upload", methods=["POST"])
@guest_gate
def guest_upload_single():
    err = _guest_upload_precheck(check_new_file=True)
    if err:
        return err
    return upload_file()

@app.route("/guest/upload/chunk", methods=["POST"])
@guest_gate
def guest_upload_chunk():
    err = _guest_upload_precheck()
    if err:
        return err
    return upload_chunk()

@app.route("/guest/upload/complete", methods=["POST"])
@guest_gate
def guest_upload_complete():
    return upload_complete()

@app.route("/guest/upload/cancel", methods=["POST"])
@guest_gate
def guest_upload_cancel():
    return upload_cancel()

@app.route("/api/settings/guest", methods=["POST"])
@login_required
def api_settings_guest():
    data = request.get_json(force=True, silent=True) or {}
    s = load_settings()
    enabled = to_bool(data.get("guest_enabled", False))
    try:
        folder = normalize_client_root_folder(data.get("guest_folder", ""))
    except ValueError:
        return jsonify({"ok": False, "msg": "Invalid folder path"}), 400
    if folder and current_mount:
        try:
            abs_folder = safe_join_mount(current_mount, folder)
        except ValueError:
            return jsonify({"ok": False, "msg": "Invalid folder path"}), 400
        if not os.path.isdir(abs_folder):
            return jsonify({"ok": False, "msg": "Selected folder does not exist on the USB drive"}), 400
    if enabled and not folder:
        return jsonify({"ok": False, "msg": "Choose a folder before enabling guest access"}), 400
    s["guest_enabled"] = enabled
    s["guest_folder"] = folder
    s["guest_allow_upload"] = to_bool(data.get("guest_allow_upload", False))
    s["guest_allow_download"] = to_bool(data.get("guest_allow_download", False))
    if not save_settings(s):
        return jsonify({"ok": False, "msg": "Failed to save settings"}), 500
    return jsonify({"ok": True, "settings": {
        "guest_enabled": s["guest_enabled"],
        "guest_folder": s["guest_folder"],
        "guest_allow_upload": s["guest_allow_upload"],
        "guest_allow_download": s["guest_allow_download"],
    }})

# -----------------------------
# Routes: index + settings API
# -----------------------------
@app.route("/")
def index():
    # SECURITY: this is the ONLY entry point of the Web UI. Nothing else
    # (File Manager, Settings, or any other route/API) is reachable until
    # the user has an authenticated session (Admin login, or Client login).
    if not is_authenticated():
        return render_template_string(LOGIN_PAGE_HTML, guest_enabled=_guest_settings()["enabled"])
    # If this session belongs to a restricted Client (not the Admin/Device
    # session), fetch that client's username so the page can greet them by
    # name. Admin sessions don't need this (their own credentials are
    # already available to them via the Settings panel).
    client_username = None
    if not is_logged_in():
        cid = get_current_client_id()
        if cid:
            client_data = get_client_by_id(cid)
            if client_data:
                client_username = client_data.get("username")
    return render_template_string(
        HTML_PAGE,
        server_is_admin=is_logged_in(),
        client_username=client_username,
        csrf_token=_get_csrf_token(),
    )

def to_bool(v):
    if isinstance(v, bool):
        return v
    if isinstance(v, str):
        return v.lower() in ["1", "true", "yes", "on"]
    return bool(v)

@app.route("/api/settings", methods=["GET"])
def api_get_settings():
    effective = get_effective_settings()
    if is_logged_in():
        return jsonify(effective)
    return jsonify({k: effective.get(k, True) for k in PERMISSION_KEYS})

@app.route("/api/settings/file", methods=["POST"])
@login_required
def api_settings_file():
    data = request.get_json(force=True)
    s = load_settings()
    for key in PERMISSION_KEYS:
        if key in data:
            s[key] = to_bool(data[key])
    # master switch for video/audio calls started by clients (see videocall.py)
    if "allow_client_calls" in data:
        s["allow_client_calls"] = to_bool(data["allow_client_calls"])
    save_settings(s)
    return jsonify({"ok": True})

@app.route("/api/settings/admin", methods=["POST"])
@login_required
def api_settings_admin():
    data = request.get_json(force=True) or {}
    new_user = str(data.get("admin_user", "")).strip()
    new_pass = str(data.get("admin_pass", ""))

    # Validate first; if anything is invalid, current settings must not change.
    if not new_user:
        return jsonify({"ok": False, "msg": "Username cannot be empty"}), 400
    if not new_pass:
        return jsonify({"ok": False, "msg": "Password cannot be empty"}), 400
    if len(new_pass) < 8:
        return jsonify({"ok": False, "msg": "Password must be at least 8 characters"}), 400

    s = load_settings()
    s["admin_user"] = new_user
    s["admin_pass_hash"] = generate_password_hash(new_pass)
    # SECURITY: bump the auth version so this session AND every other
    # existing session (any browser/tab) is invalidated immediately; only
    # the brand-new credentials will work for any login from now on.
    s["admin_auth_version"] = secrets.token_hex(8)
    if not save_settings(s):
        return jsonify({"ok": False, "msg": "Failed to save settings"}), 500

    session.clear()
    return jsonify({
        "ok": True,
        "msg": "Credentials updated successfully. Please log in again.",
        "relogin": True
    })

@app.route("/api/settings/hotspot", methods=["POST"])
@login_required
def api_settings_hotspot():
    data = request.get_json(force=True)
    s = load_settings()
    if "hotspot_ssid" in data:
        new_ssid = str(data["hotspot_ssid"]).strip()
        if new_ssid:
            s["hotspot_ssid"] = new_ssid
    if "hotspot_psk" in data:
        new_psk = str(data["hotspot_psk"])
        if new_psk and len(new_psk) < 8:
            return jsonify({"ok": False, "msg": "Hotspot password must be at least 8 characters"}), 400
        if new_psk:
            s["hotspot_psk"] = new_psk
    save_settings(s)
    try:
        apply_hotspot_settings(s["hotspot_ssid"], s["hotspot_psk"])
    except Exception as e:
        print("[HOTSPOT] Apply failed:", e)
    return jsonify({"ok": True})

@app.route("/api/mount_status")
def api_mount_status():
    global current_mount
    mounted = False
    try:
        if current_mount and os.path.exists(current_mount) and os.path.ismount(current_mount):
            mounted = True
    except Exception:
        mounted = False
    return jsonify({"mounted": mounted, "mount": current_mount or ""})

@app.route("/download")
def download_file_query():
    settings = get_effective_settings()
    if not settings.get("allow_download", True):
        return "Download disabled by settings", 403
    file = request.args.get('file')
    mount_root = get_effective_mount_root()
    if not mount_root or not file:
        return "No file specified or no USB mounted", 400
    try:
        abs_path = safe_join_mount(mount_root, file)
        if not os.path.exists(abs_path) or not os.path.isfile(abs_path):
            return "File not found", 404
        directory = os.path.dirname(abs_path)
        filename = os.path.basename(abs_path)
        try:
            log_activity("download", file)
        except Exception:
            pass
        return send_from_directory(directory, filename, as_attachment=True)
    except ValueError:
        return "Invalid path", 400
    except Exception as e:
        return f"Download failed: {e}", 500

@app.route("/api/progress")
def api_progress():
    dirq = request.args.get('dir', '/')
    filename = request.args.get('filename')
    mount_root = get_effective_mount_root()
    if not mount_root or not filename:
        return jsonify({"bytes": 0}), 200
    filename = os.path.basename(filename)
    try:
        save_dir = safe_join_mount(mount_root, dirq)
        save_path = os.path.join(save_dir, filename)
        progress_file = save_path + ".progress"
        if os.path.exists(progress_file):
            with open(progress_file, "r") as f:
                val = int(f.read().strip() or 0)
                return jsonify({"bytes": val}), 200
    except Exception:
        pass
    return jsonify({"bytes": 0}), 200

@app.route("/api/list")
def api_list():
    global current_mount
    mount_root = get_effective_mount_root()
    if not mount_root or not os.path.exists(mount_root):
        return jsonify({"entries": [], "sdinfo": "No USB mounted"}), 200
    dirq = request.args.get('dir', '/')
    try:
        target = safe_join_mount(mount_root, dirq)
    except ValueError:
        return "Invalid dir", 400
    settings = get_effective_settings()
    # اگر دانلود غیرفعال است و گزینه نمایش فایل‌ها نیز غیرفعال باشد → لیست خالی
    if not settings.get("allow_download", True) and not settings.get("allow_show_files_when_download_disabled", True):
        return jsonify({"entries": [], "sdinfo": get_sd_info_text(current_mount), "settings": settings, "quota": _quota_for_list()})
    entries = []
    try:
        all_names = sorted(os.listdir(target), key=lambda s: s.casefold())
        all_names = [name for name in all_names if not (name.endswith('.progress') or name.endswith(UPLOAD_FILE_SUFFIX))]
        for name in all_names:
            if os.path.exists(os.path.join(target, name + ".progress")):
                continue
            path = os.path.join(target, name)
            isdir = os.path.isdir(path)
            size = 0
            if not isdir:
                try:
                    size = os.path.getsize(path)
                except:
                    size = 0
            entries.append({"name": name, "isdir": isdir, "size": size})
    except Exception as e:
        return f"Failed to list: {e}", 500
    sdinfo = get_sd_info_text(current_mount)
    return jsonify({"entries": entries, "sdinfo": sdinfo, "settings": settings, "quota": _quota_for_list()})

MAX_SEARCH_RESULTS = 500

@app.route("/api/search")
def api_search():
    settings = get_effective_settings()
    if not settings.get("allow_search", True):
        return jsonify({"ok": False, "msg": "Search disabled by settings"}), 403
    # اگر دانلود غیرفعال است و گزینه نمایش فایل‌ها نیز غیرفعال باشد → نتیجه خالی
    if not settings.get("allow_download", True) and not settings.get("allow_show_files_when_download_disabled", True):
        return jsonify({"ok": True, "entries": [], "truncated": False})
    mount_root = get_effective_mount_root()
    if not mount_root or not os.path.exists(mount_root):
        return jsonify({"ok": True, "entries": [], "truncated": False})
    query = (request.args.get('q') or '').strip().lower()
    if not query:
        return jsonify({"ok": True, "entries": [], "truncated": False})
    dirq = request.args.get('dir', '/')
    try:
        start_dir = safe_join_mount(mount_root, dirq)
    except ValueError:
        return jsonify({"ok": False, "msg": "Invalid dir"}), 400
    if not os.path.isdir(start_dir):
        return jsonify({"ok": True, "entries": [], "truncated": False})
    results = []
    truncated = False
    try:
        # followlinks=True: a multi-folder-restricted client's `mount_root`
        # (see get_effective_mount_root/_build_client_virtual_root) is a
        # directory of symlinks, one per assigned folder. Without this,
        # os.walk would list those folders but never descend into them, so
        # search from the top level would silently miss every result. This
        # is safe here because every symlink involved was created by us to
        # point at that same client's own assigned folders.
        for root, dirs, files in os.walk(start_dir, followlinks=True):
            names = [(d, True) for d in dirs] + [(f, False) for f in files if not (f.endswith('.progress') or f.endswith('.uploaded') or f.endswith(UPLOAD_FILE_SUFFIX))]
            for name, isdir in names:
                if query not in name.lower():
                    continue
                if not isdir and os.path.exists(os.path.join(root, name + ".progress")):
                    continue
                abs_path = os.path.join(root, name)
                # NOTE: paths are returned relative to `mount_root` (the
                # session's effective root, which for a restricted client is
                # their assigned subfolder, not the physical USB root) so
                # they line up with the same "dir" values /api/list and the
                # rest of the file routes use for this session.
                rel_path = os.path.relpath(abs_path, mount_root)
                rel_path = '/' + rel_path.replace(os.sep, '/')
                size = 0
                if not isdir:
                    try:
                        size = os.path.getsize(abs_path)
                    except Exception:
                        size = 0
                results.append({
                    "name": name,
                    "path": rel_path,
                    "dir": '/' + os.path.relpath(root, mount_root).replace(os.sep, '/').lstrip('.'),
                    "isdir": isdir,
                    "size": size,
                })
                if len(results) >= MAX_SEARCH_RESULTS:
                    truncated = True
                    break
            if truncated:
                break
    except Exception as e:
        return jsonify({"ok": False, "msg": f"Search failed: {e}"}), 500
    try:
        log_activity("search", f"q='{query}' in {dirq}")
    except Exception:
        pass
    results.sort(key=lambda x: (not x["isdir"], x["name"].casefold()))
    return jsonify({"ok": True, "entries": results, "truncated": truncated})

def get_sd_info_text(mount_point):
    try:
        du = shutil.disk_usage(mount_point)
        total = du.total
        used = du.total - du.free
        free = du.free
        def fmt(b):
            for unit in ['B','KB','MB','GB','TB']:
                if b < 1024:
                    return f"{b:.2f} {unit}"
                b /= 1024
            return f"{b:.2f} PB"
        usb_name = os.path.basename(mount_point.rstrip('/')) or "USB"
        text = f"USB Name: {usb_name}\nTotal Size: {fmt(total)}\nUsed: {fmt(used)}\nFree: {fmt(free)}"
        return text
    except Exception as e:
        return f"SD info error: {e}"

@app.route("/api/check_exists")
def api_check_exists():
    mount_root = get_effective_mount_root()
    if not mount_root or not os.path.exists(mount_root):
        return jsonify({"exists": False})
    dirq = request.args.get('dir', '/')
    filename = request.args.get('filename', '')
    if not filename:
        return jsonify({"exists": False})
    try:
        target_dir = safe_join_mount(mount_root, dirq)
    except ValueError:
        return jsonify({"exists": False})
    target_path = os.path.join(target_dir, filename)
    return jsonify({"exists": os.path.exists(target_path)})

@app.route("/upload", methods=["POST"])
def upload_file():
    settings = get_effective_settings()
    if not settings.get("allow_upload", True):
        return "Upload disabled by settings", 403
    mount_root = get_effective_mount_root()
    if not mount_root:
        return "No USB mounted", 400
    dirq = request.args.get('dir', '/')
    filename = request.args.get('filename')
    total_size = request.args.get('size', type=int)
    if not filename or total_size is None:
        return "Missing filename or size", 400
    # SECURITY: never trust the incoming filename for path construction (same
    # protection /upload/chunk already applies) - without this, a crafted
    # filename containing "../" could write outside of `save_dir`, which
    # would defeat a client's folder restriction (or even escape the USB
    # mount entirely).
    filename = os.path.basename(filename)
    if not filename or filename in (".", ".."):
        return "Invalid filename", 400
    try:
        save_dir = safe_join_mount(mount_root, dirq)
    except ValueError:
        return "Invalid dir", 400
    if not guard_virtual_root_write(mount_root, save_dir):
        return "Choose one of your assigned folders first", 400
    with upload_sessions_lock:
        _q_reserved = _quota_reserved_unlocked(get_current_client_id())
    _q_err = _quota_check_upload(total_size, _q_reserved)
    if _q_err:
        return _q_err[0], _q_err[1]
    os.makedirs(save_dir, exist_ok=True)
    save_path = os.path.join(save_dir, filename)
    progress_file = save_path + ".progress"
    written = 0
    is_video = any(filename.lower().endswith(ext) for ext in ['.mp4', '.mkv', '.avi', '.mov', '.wmv', '.flv', '.webm', '.m4v'])
    chunk_size = 4 * 1024 * 1024 if is_video else 1024 * 1024
    try:
        with open(save_path, "wb") as f:
            while True:
                chunk = request.stream.read(chunk_size)
                if not chunk:
                    break
                f.write(chunk)
                written += len(chunk)
                if written > total_size:
                    raise ValueError("Upload is larger than the declared size")
                with open(progress_file, "w") as pf:
                    pf.write(str(written))
        if written != total_size:
            os.remove(save_path)
            if os.path.exists(progress_file):
                os.remove(progress_file)
            return f"Upload incomplete: expected {total_size} bytes, got {written}", 400
        try:
            if os.path.exists(progress_file):
                os.remove(progress_file)
        except:
            pass
        _quota_record_upload(save_path, written)
        try:
            log_activity("upload", os.path.join(dirq, filename))
        except Exception:
            pass
        return "", 200
    except Exception as e:
        try:
            if os.path.exists(save_path):
                os.remove(save_path)
            if os.path.exists(progress_file):
                os.remove(progress_file)
        except:
            pass
        return f"Upload failed: {e}", 500

# -----------------------------
# Chunked Upload (large files, e.g. through Cloudflare Tunnel)
# -----------------------------
# Every request below carries at most CHUNK_SIZE bytes of file data, so a
# file of any size can be uploaded without any single HTTP request ever
# exceeding Cloudflare's per-request limit. Data is streamed sequentially into
# a unique per-upload .upload temp file; the temp file only becomes the real file
# (via an atomic rename) once every chunk has arrived and the total size has
# been verified. Anything short of that leaves nothing visible under the
# final filename.
@app.route("/upload/chunk", methods=["POST"])
def upload_chunk():
    settings = get_effective_settings()
    if not settings.get("allow_upload", True):
        return jsonify({"ok": False, "msg": "Upload disabled by settings"}), 403
    mount_root = get_effective_mount_root()
    if not mount_root:
        return jsonify({"ok": False, "msg": "No USB mounted"}), 400

    def _param(name, cast=str):
        val = request.args.get(name)
        if val is None:
            val = request.form.get(name)
        if val is None:
            return None
        if cast is int:
            try:
                return int(val)
            except (TypeError, ValueError):
                return None
        return val

    upload_id = _param("upload_id")
    filename = _param("filename")
    dirq = _param("dir") or "/"
    total_size = _param("total_size", int)
    chunk_index = _param("chunk_index", int)
    total_chunks = _param("total_chunks", int)

    if not upload_id or not filename or total_size is None or chunk_index is None or total_chunks is None:
        return jsonify({"ok": False, "msg": "Missing chunk parameters"}), 400
    if total_size < 0 or total_chunks <= 0 or chunk_index < 0 or chunk_index >= total_chunks:
        return jsonify({"ok": False, "msg": "Invalid chunk parameters"}), 400

    # SECURITY: never trust the incoming filename for path construction.
    # Same protection the existing single-shot /upload route relies on
    # (safe_join_mount for the directory, basename for the filename) so a
    # crafted upload_id/filename/dir cannot be used to write outside the
    # allowed USB mount directory.
    filename = os.path.basename(filename)
    if not filename or filename in (".", ".."):
        return jsonify({"ok": False, "msg": "Invalid filename"}), 400

    try:
        save_dir = safe_join_mount(mount_root, dirq)
    except ValueError:
        return jsonify({"ok": False, "msg": "Invalid dir"}), 400
    if not guard_virtual_root_write(mount_root, save_dir):
        return jsonify({"ok": False, "msg": "Choose one of your assigned folders first"}), 400

    os.makedirs(save_dir, exist_ok=True)
    final_path = os.path.join(save_dir, filename)
    # Each upload gets its own temporary path. This is critical when two users
    # upload files with the same filename at the same time: they must never
    # share or delete each other's .upload file. The hash keeps the client-
    # supplied upload_id out of the filesystem path while remaining stable for
    # every chunk belonging to this upload.
    upload_token = hashlib.sha256(str(upload_id).encode("utf-8")).hexdigest()[:32]
    upload_path = final_path + "." + upload_token + UPLOAD_FILE_SUFFIX

    with upload_sessions_lock:
        session = upload_sessions.get(upload_id)
        if chunk_index == 0:
            # Client storage quota (admin/guest uploads are not affected).
            _q_reserved = _quota_reserved_unlocked(get_current_client_id(), exclude_id=upload_id)
            _q_err = _quota_check_upload(total_size, _q_reserved)
            if _q_err:
                return jsonify({"ok": False, "msg": _q_err[0]}), _q_err[1]
            # (Re-)starting this upload from scratch: drop any previous
            # session under this id and any stale .upload file left over
            # from an earlier failed attempt at the same target path, then
            # open a brand new temp file. Resume is intentionally NOT
            # supported - every re-upload starts completely from the
            # beginning.
            if session is not None:
                try:
                    session["file_handle"].close()
                except Exception:
                    pass
            try:
                if os.path.exists(upload_path):
                    os.remove(upload_path)
            except Exception:
                pass
            try:
                fh = open(upload_path, "wb")
            except Exception as e:
                return jsonify({"ok": False, "msg": f"Failed to start upload: {e}"}), 500
            session = {
                "expected_index": 0,
                "written": 0,
                "total_size": total_size,
                "total_chunks": total_chunks,
                "upload_path": upload_path,
                "final_path": final_path,
                "dirq": dirq,
                "filename": filename,
                "file_handle": fh,
                "lock": threading.Lock(),
                "active": True,
                "client_id": get_current_client_id(),
            }
            upload_sessions[upload_id] = session
        else:
            if session is None or session["upload_path"] != upload_path:
                # Server restarted, session expired, or client/filename
                # mismatch mid-upload. Do not write out of sequence.
                return jsonify({"ok": False, "msg": "Unknown or expired upload session, restart the upload"}), 409

    with session["lock"]:
        # Guard against cancelled/finished sessions and out-of-order / duplicate chunks.
        if not session.get("active", True):
            return jsonify({"ok": False, "msg": "Upload session is no longer active"}), 409
        if chunk_index != session["expected_index"] or total_size != session["total_size"] or total_chunks != session["total_chunks"]:
            _abort_upload_session(upload_id, session)
            return jsonify({"ok": False, "msg": "Chunk out of sequence"}), 400

        # Only MAX_CONCURRENT_UPLOAD_WRITES chunks (system-wide, across all
        # users/uploads) are allowed to read+write at once; everyone else
        # queues here until a slot is free. Keeps disk I/O bounded no matter
        # how many people upload at the same time.
        upload_write_semaphore.acquire()
        try:
            # IMPORTANT: never use request.get_data() here.  It buffers the
            # complete chunk in RAM, which is dangerous on a Pi Zero W and can
            # make simultaneous uploads fail with 503/connection errors.
            # Stream the request body directly to the temporary file in small
            # blocks instead.  This keeps RAM usage essentially independent of
            # the chunk size.
            written_this_chunk = 0
            try:
                while True:
                    block = request.stream.read(1024 * 1024)  # 1 MiB RAM buffer
                    if not block:
                        break
                    written_this_chunk += len(block)
                    if written_this_chunk > CHUNK_SIZE:
                        raise ValueError("Chunk exceeds CHUNK_SIZE")
                    session["file_handle"].write(block)
                if written_this_chunk <= 0:
                    raise ValueError("Empty chunk")
                if session["written"] + written_this_chunk > session["total_size"]:
                    raise ValueError("Upload is larger than the declared size")
                # Do not fsync after every chunk. On a Pi Zero W + USB storage,
                # forcing a physical flush after every 32 MiB chunk can severely
                # reduce throughput. The final upload completion step performs one
                # fsync before the temporary file is renamed to its real filename.
                session["file_handle"].flush()
            except Exception as e:
                _abort_upload_session(upload_id, session)
                return jsonify({"ok": False, "msg": f"Chunk write failed: {e}"}), 400

            session["written"] += written_this_chunk
            session["expected_index"] += 1
        finally:
            upload_write_semaphore.release()

    return jsonify({"ok": True, "received": session["written"]}), 200


@app.route("/upload/complete", methods=["POST"])
def upload_complete():
    settings = get_effective_settings()
    if not settings.get("allow_upload", True):
        return jsonify({"ok": False, "msg": "Upload disabled by settings"}), 403

    data = request.get_json(force=True, silent=True) or {}
    upload_id = data.get("upload_id") or request.args.get("upload_id")
    if not upload_id:
        return jsonify({"ok": False, "msg": "Missing upload_id"}), 400

    with upload_sessions_lock:
        session = upload_sessions.pop(upload_id, None)
    if session is None:
        return jsonify({"ok": False, "msg": "Unknown or already finished upload session"}), 404

    with session["lock"]:
        session["active"] = False
        upload_path = session["upload_path"]

        # The chunk writer intentionally does not fsync every 32 MiB chunk.
        # Perform one final flush + fsync here, immediately before finalization,
        # so the completed file is durable without paying the fsync latency for
        # every individual chunk.
        try:
            session["file_handle"].flush()
            os.fsync(session["file_handle"].fileno())
        except Exception as e:
            try:
                session["file_handle"].close()
            except Exception:
                pass
            try:
                if os.path.exists(upload_path):
                    os.remove(upload_path)
            except Exception:
                pass
            return jsonify({"ok": False, "msg": f"Failed to sync uploaded file: {e}"}), 500

        try:
            session["file_handle"].close()
        except Exception:
            pass
        final_path = session["final_path"]
        total_size = session["total_size"]

        try:
            actual_size = os.path.getsize(upload_path)
        except Exception:
            actual_size = -1

        # Verify every chunk actually arrived AND the resulting size matches
        # exactly what the client promised before ever considering this a
        # success.
        if actual_size != total_size or session["expected_index"] != session["total_chunks"]:
            try:
                if os.path.exists(upload_path):
                    os.remove(upload_path)
            except Exception:
                pass
            return jsonify({"ok": False, "msg": f"Upload incomplete: expected {total_size} bytes, got {actual_size}"}), 400

        try:
            # Never overwrite a file that appeared after the client's initial
            # conflict check. This closes the race where two users upload the
            # same filename at nearly the same time.
            if os.path.exists(final_path):
                if os.path.exists(upload_path):
                    os.remove(upload_path)
                return jsonify({"ok": False, "msg": "A file with this name already exists"}), 409
            # Atomic rename on the same filesystem: the final filename never
            # becomes visible until the complete size check above has passed.
            os.rename(upload_path, final_path)
        except Exception as e:
            try:
                if os.path.exists(upload_path):
                    os.remove(upload_path)
            except Exception:
                pass
            return jsonify({"ok": False, "msg": f"Failed to finalize upload: {e}"}), 500

        _quota_record_upload(final_path, total_size)
        try:
            log_activity("upload", os.path.join(session["dirq"], session["filename"]))
        except Exception:
            pass

    return jsonify({"ok": True}), 200


@app.route("/upload/cancel", methods=["POST"])
def upload_cancel():
    # Client-initiated abort (e.g. it detected a failed chunk request and is
    # telling the server to give up on this session) - always best-effort,
    # never fails loudly since the goal is just "make sure no partial file
    # is left behind".
    data = request.get_json(force=True, silent=True) or {}
    upload_id = data.get("upload_id") or request.args.get("upload_id")
    if not upload_id:
        return jsonify({"ok": False, "msg": "Missing upload_id"}), 400
    with upload_sessions_lock:
        session = upload_sessions.pop(upload_id, None)
    if session is not None:
        session["active"] = False
        try:
            session["file_handle"].close()
        except Exception:
            pass
        try:
            if os.path.exists(session["upload_path"]):
                os.remove(session["upload_path"])
        except Exception:
            pass
    return jsonify({"ok": True}), 200


@app.route("/delete", methods=["POST"])
def delete_file():
    _require_csrf()
    settings = get_effective_settings()
    if not settings.get("allow_delete", True):
        return "Delete disabled by settings", 403
    mount_root = get_effective_mount_root()
    if request.method == "POST":
        name = request.form.get("name")
        if not mount_root or not name:
            return redirect("/")
        try:
            path = safe_join_mount(mount_root, name)
        except ValueError:
            return redirect("/")
        _qrel = _quota_rel(path)
        try:
            if os.path.isfile(path):
                os.remove(path)
                remove_uploaded_marker(path)
                _quota_forget_rel(_qrel)
                log_activity("delete", name)
            elif os.path.isdir(path):
                shutil.rmtree(path)
                _quota_forget_rel(_qrel)
                log_activity("delete", name)
        except:
            pass
        return redirect("/")
    else:
        fileq = request.args.get('file')
        dirq = request.args.get('dir','/')
        if not mount_root or not fileq:
            return "Missing parameters",400
        try:
            target = safe_join_mount(mount_root, dirq)
            abs_path = safe_join_mount(target,fileq) if not fileq.startswith('/') else safe_join_mount(mount_root,fileq)
        except ValueError:
            return "Invalid path",400
        _qrel = _quota_rel(abs_path)
        try:
            if os.path.isfile(abs_path):
                os.remove(abs_path)
                remove_uploaded_marker(abs_path)
            elif os.path.isdir(abs_path):
                shutil.rmtree(abs_path)
            else:
                return "Not found",404
            _quota_forget_rel(_qrel)
            try:
                log_activity("delete", os.path.join(dirq, fileq))
            except Exception:
                pass
            return "",200
        except Exception as e:
            return f"Delete failed: {e}",500

@app.route("/rename", methods=["POST"])
def rename_file():
    _require_csrf()
    settings = get_effective_settings()
    if not settings.get("allow_rename", True):
        return "Rename disabled by settings", 403
    mount_root = get_effective_mount_root()
    if request.method == "POST":
        oldname = request.form.get("oldname")
        newname = request.form.get("newname")
        if not mount_root or not oldname or not newname:
            return redirect("/")
        try:
            oldpath = safe_join_mount(mount_root, oldname)
            newpath = safe_join_mount(mount_root, newname)
        except ValueError:
            return redirect("/")
        if not guard_virtual_root_write(mount_root, os.path.dirname(newpath)):
            return redirect("/")
        _qold = _quota_rel(oldpath)
        try:
            os.rename(oldpath,newpath)
            _quota_move_rel(_qold, _quota_rel(newpath))
            old_marker = oldpath + ".uploaded"
            new_marker = newpath + ".uploaded"
            if os.path.exists(old_marker):
                try:
                    os.rename(old_marker, new_marker)
                except:
                    pass
            log_activity("rename", f"{oldname} -> {newname}")
        except:
            pass
        return redirect("/")
    else:
        fileq = request.args.get('file')
        newname = request.args.get('newname')
        dirq = request.args.get('dir','/')
        if not mount_root or not fileq or not newname:
            return "Missing parameters",400
        try:
            base_dir = safe_join_mount(mount_root, dirq)
            abs_old = safe_join_mount(base_dir,fileq) if not fileq.startswith('/') else safe_join_mount(mount_root,fileq)
            abs_new = os.path.join(os.path.dirname(abs_old), newname)
            abs_new = os.path.abspath(abs_new)
            mount_abs = os.path.abspath(mount_root)
            if os.path.commonpath([mount_abs, abs_new]) != mount_abs:
                return "Invalid new name/path",400
            if not guard_virtual_root_write(mount_root, os.path.dirname(abs_new)):
                return "Choose one of your assigned folders first",400
            _qold = _quota_rel(abs_old)
            os.rename(abs_old, abs_new)
            _quota_move_rel(_qold, _quota_rel(abs_new))
            old_marker = abs_old + ".uploaded"
            new_marker = abs_new + ".uploaded"
            if os.path.exists(old_marker):
                try:
                    os.rename(old_marker, new_marker)
                except:
                    pass
            try:
                log_activity("rename", f"{os.path.join(dirq, fileq)} -> {newname}")
            except Exception:
                pass
            return "",200
        except ValueError:
            return "Invalid path",400
        except Exception as e:
            return f"Rename failed: {e}",500

@app.route("/mkdir", methods=["POST"])
def make_dir():
    _require_csrf()
    settings = get_effective_settings()
    if not settings.get("allow_mkdir", True):
        return "Create folder disabled by settings", 403
    mount_root = get_effective_mount_root()
    if request.method == "POST":
        foldername = request.form.get("foldername")
        if not mount_root or not foldername:
            return redirect("/")
        try:
            path = safe_join_mount(mount_root, foldername)
        except ValueError:
            return redirect("/")
        if not guard_virtual_root_write(mount_root, path):
            return redirect("/")
        try:
            os.makedirs(path,exist_ok=True)
            log_activity("mkdir", foldername)
        except:
            pass
        return redirect("/")
    else:
        dirq = request.args.get('dir')
        if not mount_root or not dirq:
            return "Missing dir",400
        try:
            target = safe_join_mount(mount_root,dirq)
            if not guard_virtual_root_write(mount_root, target):
                return "Choose one of your assigned folders first",400
            os.makedirs(target,exist_ok=True)
            try:
                log_activity("mkdir", dirq)
            except Exception:
                pass
            return "",200
        except ValueError:
            return "Invalid path",400
        except Exception as e:
            return f"mkdir failed: {e}",500

def run_web_server():
    print(f"[INFO] Flask در حال اجرا روی http://0.0.0.0:{WEB_PORT}")
    # threaded=True: lightweight requests (file listing, settings, login,
    # etc.) from other users must NOT freeze up while someone else's big
    # chunk is being written to the USB drive. The actual disk-write work is
    # what gets throttled/queued (see UPLOAD_WRITE_SEMAPHORE), not the
    # server's ability to accept and start handling requests.
    app.run(host='0.0.0.0',port=WEB_PORT,debug=False,use_reloader=False,threaded=True)

def run_cmd_out(cmd, timeout=20):
    try:
        res = subprocess.run(cmd, shell=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, timeout=timeout)
        return res.returncode, res.stdout.strip()
    except Exception as e:
        return 1, str(e)

def apply_hotspot_settings(ssid, psk):
    if not ssid or str(ssid).strip() == "":
        return False, "[HOTSPOT] Empty SSID, skipping apply."
    ssid = str(ssid).strip()
    psk = str(psk or "").strip()
    if psk and len(psk) < 8:
        return False, "[HOTSPOT] PSK must be at least 8 characters."
    if not shutil.which("nmcli"):
        return False, "[HOTSPOT] nmcli not found. Install NetworkManager or use hostapd fallback."
    rc, out = run_cmd_out("systemctl is-active NetworkManager")
    if rc != 0 or "active" not in out.lower():
        return False, "[HOTSPOT] NetworkManager is not active. Enable/start it (sudo systemctl enable --now NetworkManager)."
    cmds_log = []
    ssid_q = shlex.quote(ssid)
    psk_q = shlex.quote(psk)
    conn_name_q = shlex.quote(HOTSPOT_CONNECTION_NAME)
    ifname_q = shlex.quote(WIFI_INTERFACE)
    rc_del, out_del = run_cmd_out(f"sudo nmcli connection delete {conn_name_q}")
    cmds_log.append(f"[DELETE] rc={rc_del} out={out_del}")
    cmds_log.append(f"[HOTSPOT] Creating new connection '{HOTSPOT_CONNECTION_NAME}'...")
    rc_add, out_add = run_cmd_out(
        f"sudo nmcli connection add type wifi ifname {ifname_q} con-name {conn_name_q} ssid {ssid_q}"
    )
    cmds_log.append(f"[ADD] rc={rc_add} out={out_add}")
    if rc_add != 0:
        return False, "\n".join(cmds_log) + "\n[HOTSPOT] Failed to create connection."
    modify_cmd = (
        f"sudo nmcli connection modify {conn_name_q} "
        f"802-11-wireless.mode ap "
        f"802-11-wireless.band bg "
        f"802-11-wireless.channel 6 "
        f"802-11-wireless.hidden no "
        f"ipv4.method shared "
        f"wifi-sec.key-mgmt wpa-psk "
        f"wifi-sec.psk {psk_q}"
    )
    rc_mod, out_mod = run_cmd_out(modify_cmd)
    cmds_log.append(f"[MODIFY] rc={rc_mod} out={out_mod}")
    if rc_mod != 0:
        return False, "\n".join(cmds_log) + "\n[HOTSPOT] Failed to configure connection."
    rc_up, out_up = run_cmd_out(f"sudo nmcli connection up {conn_name_q}")
    cmds_log.append(f"[UP] rc={rc_up} out={out_up}")
    success = rc_up == 0
    return success, "\n".join(cmds_log)

def try_mount(device, mount_point, fstype_hint=None):
    os.makedirs(mount_point, exist_ok=True)
    attempts = []
    if fstype_hint:
        ft = fstype_hint.lower()
        if 'ntfs' in ft:
            attempts.append(
                f"sudo mount -t ntfs-3g -o uid=1000,gid=1000,dmask=000,fmask=111,utf8,big_writes,streams_interface=windows '{device}' '{mount_point}'"
            )
            attempts.append(
                f"sudo mount -t ntfs-3g -o uid=1000,gid=1000,umask=000,utf8 '{device}' '{mount_point}'"
            )
        elif 'exfat' in ft:
            attempts.append(
                f"sudo mount -t exfat -o uid=1000,gid=1000,umask=000,utf8,dmask=000,fmask=111,noatime '{device}' '{mount_point}'"
            )
            attempts.append(
                f"sudo mount.exfat-fuse -o uid=1000,gid=1000,umask=000,utf8,noatime '{device}' '{mount_point}'"
            )
        elif 'vfat' in ft or 'fat' in ft:
            attempts.append(
                f"sudo mount -t vfat -o uid=1000,gid=1000,umask=000,utf8,iocharset=utf8,shortname=mixed,flush '{device}' '{mount_point}'"
            )
        else:
            attempts.append(
                f"sudo mount -o uid=1000,gid=1000,utf8,noatime '{device}' '{mount_point}'"
            )
    attempts += [
        f"sudo mount -t exfat -o uid=1000,gid=1000,umask=000,utf8,noatime '{device}' '{mount_point}'",
        f"sudo mount -t ntfs-3g -o uid=1000,gid=1000,umask=000,utf8,big_writes '{device}' '{mount_point}'",
        f"sudo mount -t vfat -o uid=1000,gid=1000,umask=000,utf8,iocharset=utf8 '{device}' '{mount_point}'",
        f"sudo mount -o uid=1000,gid=1000,utf8,noatime '{device}' '{mount_point}'"
    ]
    last_out = ""
    for cmd in attempts:
        code, out = run_cmd_out(cmd)
        last_out = f"[{cmd}] -> rc={code} out={out}"
        if code == 0:
            if os.path.ismount(mount_point):
                test_file = os.path.join(mount_point, ".mount_test")
                try:
                    with open(test_file, 'w') as f:
                        f.write('test')
                    os.remove(test_file)
                    return True, last_out
                except:
                    continue
    return False, last_out

def find_removable_partitions():
    rc, out = run_cmd_out("lsblk -J -o NAME,FSTYPE,TYPE,MOUNTPOINT,RM")
    if rc != 0:
        return []
    try:
        j = json.loads(out)
    except Exception:
        return []
    parts = []
    def walk(dev):
        children = dev.get('children') or []
        for c in children:
            name = c.get('name','')
            typ = c.get('type','')
            rm = c.get('rm', 0)
            fstype = c.get('fstype','') or ''
            mnt = c.get('mountpoint') or ''
            parent_rm = dev.get('rm', 0)
            if typ == 'part' and (str(rm) == "1" or str(parent_rm) == "1" or name.startswith('sd')):
                parts.append({
                    "name": name,
                    "fstype": fstype,
                    "mountpoint": mnt
                })
        for c in children:
            walk(c)
    for d in j.get('blockdevices', []):
        walk(d)
    return parts

def detect_and_mount_usb():
    global current_mount
    threading.Thread(target=run_web_server, daemon=True).start()
    print("[INFO] Web server started, entering USB detection loop...")
    while True:
        mounted = None
        parts = find_removable_partitions()
        if parts:
            for p in parts:
                device = f"/dev/{p['name']}"
                if p['mountpoint'] and os.path.ismount(p['mountpoint']):
                    mounted = p['mountpoint']
                    print(f"[INFO] Found already-mounted removable: {device} -> {mounted}")
                    break
                print(f"[INFO] Trying to mount {device} (fstype={p['fstype']}) to {USB_MOUNT} ...")
                ok, out = try_mount(device, USB_MOUNT, fstype_hint=p['fstype'])
                print(f"[MOUNT] {device} mount attempt result: {ok}, info: {out}")
                if ok and os.path.ismount(USB_MOUNT):
                    mounted = USB_MOUNT
                    break
        else:
            mounted = None
        if mounted and os.path.ismount(mounted):
            if current_mount != mounted:
                print(f"[INFO] USB mounted at: {mounted}")
                try:
                    cleanup_orphaned_uploads(mounted)
                except Exception:
                    pass
            _mount_changed = (current_mount != mounted)
            current_mount = mounted
            if _mount_changed:
                try:
                    _quota_fp_cache["ts"] = 0.0
                    _quota_sync_device()
                except Exception as e:
                    print("[QUOTA] sync after mount failed:", e)
            led.on()
        else:
            if current_mount is not None:
                print("[INFO] USB removed or not mounted anymore")
            current_mount = None
            led.off()
        time.sleep(1)

ACTIVITY_LOG_PAGE_HTML = r"""
<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1">
<title>Activity Log - eleXify</title>
<script>
  (function(){
    try{
      var t = localStorage.getItem('ui-theme');
      if (t === 'dark') document.documentElement.setAttribute('data-theme', 'dark');
    } catch(e){}
  })();
</script>
<style>
  :root{
    --bg: #f8fafc;
    --panel: #ffffff;
    --surface-alt: #f1f5f9;
    --overlay: rgba(15, 23, 42, 0.45);
    --accent: #2563eb;
    --accent-2: #1e40af;
    --accent-light: #3b82f6;
    --muted: #334155;
    --muted-2: #64748b;
    --border-light: #e2e8f0;
    --card-shadow: 0 20px 25px -5px rgba(0, 0, 0, 0.05), 0 10px 10px -5px rgba(0, 0, 0, 0.01);
    --radius: 16px;
    --radius-sm: 12px;
    --transition: all 0.2s ease;
  }
  html[data-theme="dark"]{
    --bg: #0f172a;
    --panel: #1e293b;
    --surface-alt: #253449;
    --overlay: rgba(0, 0, 0, 0.6);
    --accent: #3b82f6;
    --accent-2: #60a5fa;
    --accent-light: #60a5fa;
    --muted: #e2e8f0;
    --muted-2: #94a3b8;
    --border-light: #334155;
    --card-shadow: 0 20px 25px -5px rgba(0, 0, 0, 0.35), 0 10px 10px -5px rgba(0, 0, 0, 0.2);
  }
  * { box-sizing: border-box; }
  body{
    font-family: 'Inter', system-ui, -apple-system, BlinkMacSystemFont, 'Segoe UI', Roboto, sans-serif;
    background: var(--bg);
    color: var(--muted);
    margin: 0;
    padding: 24px;
    -webkit-font-smoothing: antialiased;
  }
  .container{ max-width: 1100px; margin: 0 auto; }
  .header{
    display: flex;
    justify-content: space-between;
    align-items: center;
    margin-bottom: 20px;
    flex-wrap: wrap;
    gap: 12px;
  }
  h1{ color: var(--accent); font-size: 26px; font-weight: 600; margin: 0; letter-spacing: -0.02em; }
  .card{
    background: var(--panel);
    border: 1px solid var(--border-light);
    border-radius: var(--radius);
    box-shadow: var(--card-shadow);
    padding: 20px;
  }
  .toolbar{ display:flex; gap:10px; align-items:center; flex-wrap: wrap; }
  .btn{
    background: transparent;
    border: 1px solid var(--accent-light);
    color: var(--accent);
    padding: 9px 14px;
    border-radius: var(--radius-sm);
    cursor: pointer;
    font-weight: 500;
    transition: var(--transition);
    font-size: 13px;
  }
  .btn:hover{ background: var(--accent); color: white; }
  .btn-danger{ border-color: #fca5a5; color: #dc2626; }
  .btn-danger:hover{ background: #dc2626; color: white; border-color: #dc2626; }
  select, input[type=text]{
    padding: 8px 12px;
    border-radius: var(--radius-sm);
    border: 1px solid var(--border-light);
    background: var(--panel);
    color: var(--muted);
    font-size: 13px;
  }
  table{ width: 100%; border-collapse: collapse; margin-top: 16px; }
  th{
    text-align: left;
    font-size: 12px;
    text-transform: uppercase;
    letter-spacing: 0.04em;
    color: var(--muted-2);
    padding: 8px 10px;
    border-bottom: 1px solid var(--border-light);
  }
  td{
    padding: 10px 10px;
    border-bottom: 1px solid var(--border-light);
    font-size: 13px;
    vertical-align: top;
    word-break: break-word;
  }
  tr:last-child td{ border-bottom: none; }
  tr:hover td{ background: var(--surface-alt); }
  .action-badge{
    display:inline-block;
    padding: 2px 8px;
    border-radius: 999px;
    font-size: 11px;
    font-weight: 600;
    color: var(--accent-2);
    background: var(--surface-alt);
    border: 1px solid var(--border-light);
    white-space: nowrap;
  }
  .mono{ font-family: monospace; font-size: 12px; color: var(--muted-2); }
  .empty-state{ text-align: center; padding: 48px; color: var(--muted-2); }
  .footer{ margin-top: 20px; text-align: center; color: var(--muted-2); font-size: 13px; }
</style>
</head>
<body>
<div class="container">
  <div class="header">
    <h1>Activity Log</h1>
    <div class="toolbar">
      <input type="text" id="filterBox" placeholder="Filter by client, IP or action...">
      <button onclick="fetchAndRender()" class="btn">⟳ Refresh</button>
      <button id="themeToggle" class="btn" onclick="toggleTheme()" title="Dark mode">🌙</button>
      <button id="clearLogBtn" class="btn btn-danger">🗑 Clear Log</button>
      <select id="autoRefresh">
        <option value="0">Auto refresh off</option>
        <option value="5" selected>5 seconds</option>
        <option value="15">15 seconds</option>
      </select>
    </div>
  </div>

  <div class="card">
    <table>
      <thead>
        <tr>
          <th style="width:150px">Time</th>
          <th style="width:200px">Client</th>
          <th style="width:110px">Action</th>
          <th>Path / Details</th>
        </tr>
      </thead>
      <tbody id="logBody"><tr><td colspan="4" class="empty-state">Loading...</td></tr></tbody>
    </table>
    <div class="footer">
      <span id="countLabel">-</span> • capped at <span id="maxLabel">-</span> entries • Last updated: <span id="lastUpdate">-</span>
    </div>
  </div>
</div>

<script>
let autoTimer = null;
let ALL_ENTRIES = [];
let currentTheme = localStorage.getItem('ui-theme') || 'light';

function applyTheme(theme){
  currentTheme = (theme === 'dark') ? 'dark' : 'light';
  localStorage.setItem('ui-theme', currentTheme);
  document.documentElement.setAttribute('data-theme', currentTheme);
  const btn = document.getElementById('themeToggle');
  if (btn) btn.textContent = currentTheme === 'dark' ? '☀️' : '🌙';
}
function toggleTheme(){ applyTheme(currentTheme === 'dark' ? 'light' : 'dark'); }

function escapeHtml(str){
  const div = document.createElement('div');
  div.textContent = str == null ? '' : String(str);
  return div.innerHTML;
}

function clientLabel(e){
  if(e.username) return escapeHtml(e.username);
  return 'Guest';
}

function formatEntryTime(e){
  if(e.ts){
    const d = new Date(e.ts * 1000);
    if(!isNaN(d.getTime())) return d.toLocaleString();
  }
  return e.time || '';
}

function renderRows(entries){
  const body = document.getElementById('logBody');
  if(!entries.length){
    body.innerHTML = '<tr><td colspan="4" class="empty-state">No activity recorded yet</td></tr>';
    return;
  }
  body.innerHTML = entries.map(e => `
    <tr>
      <td class="mono">${escapeHtml(formatEntryTime(e))}</td>
      <td>${clientLabel(e)}${e.ip ? `<div class="mono">${escapeHtml(e.ip)}</div>` : ''}</td>
      <td><span class="action-badge">${escapeHtml(e.action || '')}</span></td>
      <td class="mono">${escapeHtml(e.path || '')}</td>
    </tr>
  `).join('');
}

function applyFilter(){
  const q = (document.getElementById('filterBox').value || '').trim().toLowerCase();
  if(!q){ renderRows(ALL_ENTRIES); return; }
  const filtered = ALL_ENTRIES.filter(e =>
    (e.username || '').toLowerCase().includes(q) ||
    (e.ip || '').toLowerCase().includes(q) ||
    (e.action || '').toLowerCase().includes(q) ||
    (e.path || '').toLowerCase().includes(q)
  );
  renderRows(filtered);
}

async function fetchAndRender(){
  try{
    const res = await fetch('/api/activity_log');
    if(!res.ok) throw new Error('Failed to fetch');
    const j = await res.json();
    ALL_ENTRIES = j.entries || [];
    document.getElementById('countLabel').textContent = ALL_ENTRIES.length + ' entries';
    document.getElementById('maxLabel').textContent = j.max_entries || '-';
    applyFilter();
    document.getElementById('lastUpdate').textContent = new Date().toLocaleTimeString();
  } catch(e){
    console.error(e);
    document.getElementById('logBody').innerHTML = '<tr><td colspan="4" class="empty-state">Error loading activity log</td></tr>';
  }
}

async function clearLog(){
  if(!confirm('Clear the entire activity log? This cannot be undone.')) return;
  try{
    const res = await fetch('/api/activity_log', { method: 'DELETE' });
    if(!res.ok) throw new Error('clear failed');
    fetchAndRender();
  } catch(e){
    alert('Failed to clear activity log.');
  }
}

document.addEventListener('DOMContentLoaded', ()=>{
  applyTheme(currentTheme);
  fetchAndRender();

  document.getElementById('autoRefresh').addEventListener('change', ()=>{
    if(autoTimer) clearInterval(autoTimer);
    const v = Number(document.getElementById('autoRefresh').value);
    if(v > 0) autoTimer = setInterval(fetchAndRender, v * 1000);
  });
  autoTimer = setInterval(fetchAndRender, 5000);

  document.getElementById('clearLogBtn').addEventListener('click', clearLog);
  document.getElementById('filterBox').addEventListener('input', applyFilter);
});
</script>
</body>
</html>
"""

@app.route('/api/my_todos', methods=['GET'])
def api_get_my_todos():
    tasks = get_todos_for_request()
    return jsonify({"ok": True, "tasks": tasks})

@app.route('/api/my_todos/<task_id>', methods=['POST'])
def api_toggle_my_todo(task_id):
    client_id = get_current_client_id()
    if not client_id:
        return jsonify({"ok": False, "msg": "Client not identified"}), 403
    # Update task in client_auth
    client_data = get_client_by_id(client_id)
    if not client_data:
        return jsonify({"ok": False, "msg": "Client not found"}), 403
    tasks = client_data.get("tasks", [])
    found = None
    for t in tasks:
        if t.get("id") == task_id:
            found = t
            break
    if not found:
        return jsonify({"ok": False, "msg": "Task not found"}), 404
    data = request.get_json(force=True) or {}
    done = data.get("done", None)
    if done is None:
        return jsonify({"ok": False, "msg": "Missing done"}), 400
    found["done"] = bool(done)
    found["updated"] = time.time()
    # Update auth
    auth = get_client_auth()
    auth[client_id] = client_data
    if not save_client_auth(auth):
        return jsonify({"ok": False, "msg": "Failed to save"}), 500
    return jsonify({"ok": True, "task": found})

# =============================================================================
# TASK MANAGER  (projects -> tasks -> assigned to clients)
# =============================================================================
# Data lives in its own file (~/.eleXify/projects.json) so it is independent of
# settings.json (and survives a settings factory-reset). Structure:
#   {
#     "projects": [ {id, name, description, color, status, due, created, updated,
#                    tasks: [ {id, title, description, assignee_id, priority,
#                              status, due, note, created, updated,
#                              completed_at, completed_by} ]} ],
#     "events":   [ {id, ts, type, project_id, project_name, task_id,
#                    task_title, by, by_admin, status, note} ],
#     "legacy_migrated": bool
#   }
# Progress of a project = done tasks / total tasks (calculated in the UI).
# All timestamps use the browser clock (X-Client-Time) when available, because
# the Raspberry Pi may have no RTC - same approach as the Activity Log.
import re as _re

TASKMGR_FILE = os.path.join(SETTINGS_DIR, "projects.json")
_tm_lock = threading.RLock()
MAX_TM_EVENTS = 300
MAX_TM_PROJECTS = 200
MAX_TM_TASKS_PER_PROJECT = 1000
_TM_PRIORITIES = ("low", "medium", "high", "urgent")
_TM_TASK_STATUSES = ("todo", "in_progress", "done")
_TM_PROJECT_STATUSES = ("active", "on_hold", "archived")
_TM_COLOR_RE = _re.compile(r"^#[0-9a-fA-F]{6}$")
_TM_DEFAULT_COLOR = "#2563eb"


def _tm_str(v, maxlen):
    return str(v if v is not None else "").strip()[:maxlen]


def _tm_date(v):
    """Return '' (no date), a valid 'YYYY-MM-DD' string, or None if invalid."""
    s = _tm_str(v, 10)
    if not s:
        return ""
    try:
        time.strptime(s, "%Y-%m-%d")
        return s
    except ValueError:
        return None


def _tm_now():
    try:
        ct = request.headers.get("X-Client-Time")
        if ct:
            v = float(ct) / 1000.0
            if v > 1e9:
                return v
    except Exception:
        pass
    return time.time()


def _tm_admin_name():
    try:
        return str(load_settings().get("admin_user", DEFAULT_ADMIN_USERNAME) or "admin")
    except Exception:
        return "admin"


def _tm_empty():
    return {"projects": [], "events": [], "legacy_migrated": False}


def _tm_read_unlocked():
    try:
        if os.path.exists(TASKMGR_FILE):
            with open(TASKMGR_FILE, "r", encoding="utf-8") as f:
                d = json.load(f)
            if isinstance(d, dict):
                if not isinstance(d.get("projects"), list):
                    d["projects"] = []
                if not isinstance(d.get("events"), list):
                    d["events"] = []
                for p in d["projects"]:
                    if not isinstance(p.get("tasks"), list):
                        p["tasks"] = []
                d.setdefault("legacy_migrated", False)
                return d
    except Exception as e:
        print("[TASKMGR] Failed to read projects file:", e)
    return _tm_empty()


def _tm_write_unlocked(data):
    try:
        os.makedirs(os.path.dirname(TASKMGR_FILE), exist_ok=True)
        fd, tmp_path = tempfile.mkstemp(dir=os.path.dirname(TASKMGR_FILE), prefix="projects_", suffix=".json")
        os.close(fd)
        with open(tmp_path, "w", encoding="utf-8") as f:
            json.dump(data, f, indent=2, ensure_ascii=False)
        os.replace(tmp_path, TASKMGR_FILE)
        try:
            os.chmod(TASKMGR_FILE, 0o600)
        except Exception:
            pass
        return True
    except Exception as e:
        print("[TASKMGR] Failed to save projects file:", e)
        return False


def _tm_migrate_legacy(data):
    """
    Older versions stored simple to-do items inside each client record
    (client['tasks']). Move them (once) into a project called
    'Imported Tasks' so nothing is lost. Returns the updated client_auth dict
    that must be saved afterwards (or None if nothing to clear).
    """
    try:
        auth = get_client_auth()
        imported = []
        touched = False
        now = time.time()
        for cid, c in auth.items():
            legacy = c.get("tasks") or []
            if not isinstance(legacy, list):
                legacy = []
            for lt in legacy:
                if not isinstance(lt, dict):
                    continue
                title = _tm_str(lt.get("text"), 140)
                if not title:
                    continue
                done = bool(lt.get("done"))
                ts = lt.get("updated") if isinstance(lt.get("updated"), (int, float)) else now
                imported.append({
                    "id": secrets.token_hex(6), "title": title, "description": "",
                    "assignee_id": cid, "priority": "medium",
                    "status": "done" if done else "todo", "due": "", "note": "",
                    "created": ts, "updated": ts,
                    "completed_at": ts if done else None,
                    "completed_by": c.get("username", "") if done else None,
                })
            if c.get("tasks"):
                c["tasks"] = []
                touched = True
        if imported:
            data["projects"].append({
                "id": secrets.token_hex(6), "name": "Imported Tasks",
                "description": "Tasks imported from the previous per-client to-do list.",
                "color": "#64748b", "status": "active", "due": "",
                "created": now, "updated": now, "tasks": imported,
            })
        data["legacy_migrated"] = True
        return auth if touched else None
    except Exception as e:
        print("[TASKMGR] Legacy migration skipped:", e)
        data["legacy_migrated"] = True
        return None


def _tm_load_unlocked():
    data = _tm_read_unlocked()
    if not data.get("legacy_migrated"):
        cleared_auth = _tm_migrate_legacy(data)
        # Write the new projects FIRST; only then clear the old per-client
        # lists, so a failure can never lose tasks.
        if _tm_write_unlocked(data) and cleared_auth is not None:
            save_client_auth(cleared_auth)
    return data


def _tm_find_project(data, pid):
    for p in data["projects"]:
        if p.get("id") == pid:
            return p
    return None


def _tm_find_task(proj, tid):
    for t in proj.get("tasks", []):
        if t.get("id") == tid:
            return t
    return None


def _tm_set_status(task, status, actor, now):
    task["status"] = status
    task["updated"] = now
    if status == "done":
        task["completed_at"] = now
        task["completed_by"] = actor
    else:
        task["completed_at"] = None
        task["completed_by"] = None


def _tm_add_event(data, proj, task, etype, actor, by_admin, now, note=""):
    data["events"].append({
        "id": secrets.token_hex(5), "ts": now, "type": etype,
        "project_id": proj["id"], "project_name": proj.get("name", ""),
        "task_id": task["id"], "task_title": task.get("title", ""),
        "by": actor, "by_admin": bool(by_admin),
        "status": task.get("status"), "note": note,
    })
    data["events"] = data["events"][-MAX_TM_EVENTS:]


def _tm_unassign_client(client_id):
    """Called when a client is deleted: keep their tasks, but unassigned."""
    try:
        with _tm_lock:
            data = _tm_load_unlocked()
            changed = False
            for p in data["projects"]:
                for t in p.get("tasks", []):
                    if t.get("assignee_id") == client_id:
                        t["assignee_id"] = None
                        changed = True
            if changed:
                _tm_write_unlocked(data)
    except Exception as e:
        print("[TASKMGR] unassign failed:", e)


# ---------------------------------------------------------------- admin API --
@app.route("/api/tm/data", methods=["GET"])
@login_required
def api_tm_data():
    with _tm_lock:
        data = _tm_load_unlocked()
        projects = data["projects"]
        events = list(reversed(data["events"][-80:]))
    clients = [{"id": cid, "username": d.get("username", "")} for cid, d in get_client_auth().items()]
    clients.sort(key=lambda c: c["username"].lower())
    return jsonify({"ok": True, "projects": projects, "events": events, "clients": clients})


def _tm_project_fields(body, proj, creating):
    """Validate + apply project fields from a request body. Returns error msg or None."""
    if creating or "name" in body:
        name = _tm_str(body.get("name"), 80)
        if not name:
            return "Project name is required"
        proj["name"] = name
    if creating or "description" in body:
        proj["description"] = _tm_str(body.get("description"), 1000)
    if creating or "color" in body:
        color = _tm_str(body.get("color"), 7) or _TM_DEFAULT_COLOR
        if not _TM_COLOR_RE.match(color):
            return "Invalid color"
        proj["color"] = color
    if creating or "due" in body:
        due = _tm_date(body.get("due"))
        if due is None:
            return "Invalid due date"
        proj["due"] = due
    if creating or "status" in body:
        st = body.get("status", "active")
        if st not in _TM_PROJECT_STATUSES:
            return "Invalid project status"
        proj["status"] = st
    return None


@app.route("/api/tm/projects", methods=["POST"])
@login_required
def api_tm_create_project():
    body = request.get_json(silent=True) or {}
    now = _tm_now()
    proj = {"id": secrets.token_hex(6), "created": now, "updated": now, "tasks": []}
    err = _tm_project_fields(body, proj, True)
    if err:
        return jsonify({"ok": False, "msg": err}), 400
    with _tm_lock:
        data = _tm_load_unlocked()
        if len(data["projects"]) >= MAX_TM_PROJECTS:
            return jsonify({"ok": False, "msg": "Project limit reached"}), 400
        data["projects"].append(proj)
        if not _tm_write_unlocked(data):
            return jsonify({"ok": False, "msg": "Failed to save"}), 500
    log_activity("Project created", proj["name"], username=_tm_admin_name())
    return jsonify({"ok": True, "project": proj})


@app.route("/api/tm/projects/<pid>", methods=["PUT"])
@login_required
def api_tm_update_project(pid):
    body = request.get_json(silent=True) or {}
    with _tm_lock:
        data = _tm_load_unlocked()
        proj = _tm_find_project(data, pid)
        if not proj:
            return jsonify({"ok": False, "msg": "Project not found"}), 404
        err = _tm_project_fields(body, proj, False)
        if err:
            return jsonify({"ok": False, "msg": err}), 400
        proj["updated"] = _tm_now()
        if not _tm_write_unlocked(data):
            return jsonify({"ok": False, "msg": "Failed to save"}), 500
    return jsonify({"ok": True, "project": proj})


@app.route("/api/tm/projects/<pid>", methods=["DELETE"])
@login_required
def api_tm_delete_project(pid):
    with _tm_lock:
        data = _tm_load_unlocked()
        proj = _tm_find_project(data, pid)
        if not proj:
            return jsonify({"ok": False, "msg": "Project not found"}), 404
        data["projects"] = [p for p in data["projects"] if p.get("id") != pid]
        if not _tm_write_unlocked(data):
            return jsonify({"ok": False, "msg": "Failed to save"}), 500
    log_activity("Project deleted", proj.get("name", ""), username=_tm_admin_name())
    return jsonify({"ok": True})


@app.route("/api/tm/projects/<pid>/tasks", methods=["POST"])
@login_required
def api_tm_create_task(pid):
    body = request.get_json(silent=True) or {}
    title = _tm_str(body.get("title"), 140)
    if not title:
        return jsonify({"ok": False, "msg": "Task title is required"}), 400
    priority = body.get("priority", "medium")
    if priority not in _TM_PRIORITIES:
        return jsonify({"ok": False, "msg": "Invalid priority"}), 400
    due = _tm_date(body.get("due"))
    if due is None:
        return jsonify({"ok": False, "msg": "Invalid due date"}), 400
    raw_ids = body.get("assignee_ids")
    if raw_ids is None:
        single = body.get("assignee_id")
        raw_ids = [single] if single else []
    if not isinstance(raw_ids, list):
        return jsonify({"ok": False, "msg": "Invalid assignees"}), 400
    auth = get_client_auth()
    ids = []
    for x in raw_ids:
        x = str(x)
        if x not in auth:
            return jsonify({"ok": False, "msg": "Unknown client"}), 400
        if x not in ids:
            ids.append(x)
    if not ids:
        ids = [None]          # unassigned task
    now = _tm_now()
    with _tm_lock:
        data = _tm_load_unlocked()
        proj = _tm_find_project(data, pid)
        if not proj:
            return jsonify({"ok": False, "msg": "Project not found"}), 404
        if len(proj["tasks"]) + len(ids) > MAX_TM_TASKS_PER_PROJECT:
            return jsonify({"ok": False, "msg": "Task limit reached for this project"}), 400
        created = []
        for cid in ids:
            task = {
                "id": secrets.token_hex(6), "title": title,
                "description": _tm_str(body.get("description"), 2000),
                "assignee_id": cid, "priority": priority, "status": "todo",
                "due": due, "note": "", "created": now, "updated": now,
                "completed_at": None, "completed_by": None,
            }
            proj["tasks"].append(task)
            created.append(task)
        proj["updated"] = now
        if not _tm_write_unlocked(data):
            return jsonify({"ok": False, "msg": "Failed to save"}), 500
        proj_name = proj.get("name", "")
    log_activity("Task created", f"{proj_name} / {title}", username=_tm_admin_name())
    return jsonify({"ok": True, "tasks": created})


@app.route("/api/tm/projects/<pid>/tasks/<tid>", methods=["PUT"])
@login_required
def api_tm_update_task(pid, tid):
    body = request.get_json(silent=True) or {}
    now = _tm_now()
    admin = _tm_admin_name()
    with _tm_lock:
        data = _tm_load_unlocked()
        proj = _tm_find_project(data, pid)
        task = _tm_find_task(proj, tid) if proj else None
        if not task:
            return jsonify({"ok": False, "msg": "Task not found"}), 404
        if "title" in body:
            title = _tm_str(body.get("title"), 140)
            if not title:
                return jsonify({"ok": False, "msg": "Task title is required"}), 400
            task["title"] = title
        if "description" in body:
            task["description"] = _tm_str(body.get("description"), 2000)
        if "priority" in body:
            if body["priority"] not in _TM_PRIORITIES:
                return jsonify({"ok": False, "msg": "Invalid priority"}), 400
            task["priority"] = body["priority"]
        if "due" in body:
            due = _tm_date(body.get("due"))
            if due is None:
                return jsonify({"ok": False, "msg": "Invalid due date"}), 400
            task["due"] = due
        if "assignee_id" in body:
            aid = body.get("assignee_id")
            if aid:
                aid = str(aid)
                if aid not in get_client_auth():
                    return jsonify({"ok": False, "msg": "Unknown client"}), 400
                task["assignee_id"] = aid
            else:
                task["assignee_id"] = None
        if "status" in body:
            st = body["status"]
            if st not in _TM_TASK_STATUSES:
                return jsonify({"ok": False, "msg": "Invalid status"}), 400
            if st != task.get("status"):
                _tm_set_status(task, st, admin, now)
                _tm_add_event(data, proj, task, "status", admin, True, now)
        task["updated"] = now
        proj["updated"] = now
        if not _tm_write_unlocked(data):
            return jsonify({"ok": False, "msg": "Failed to save"}), 500
    return jsonify({"ok": True, "task": task})


@app.route("/api/tm/projects/<pid>/tasks/<tid>", methods=["DELETE"])
@login_required
def api_tm_delete_task(pid, tid):
    with _tm_lock:
        data = _tm_load_unlocked()
        proj = _tm_find_project(data, pid)
        task = _tm_find_task(proj, tid) if proj else None
        if not task:
            return jsonify({"ok": False, "msg": "Task not found"}), 404
        proj["tasks"] = [t for t in proj["tasks"] if t.get("id") != tid]
        proj["updated"] = _tm_now()
        if not _tm_write_unlocked(data):
            return jsonify({"ok": False, "msg": "Failed to save"}), 500
    return jsonify({"ok": True})


# --------------------------------------------------------------- client API --
@app.route("/api/my_tasks", methods=["GET"])
def api_my_tasks():
    """Tasks assigned to the logged-in client (and ONLY theirs)."""
    cid = get_current_client_id()
    client = get_client_by_id(cid) if cid else None
    if not client:
        return jsonify({"ok": True, "is_client": False, "tasks": []})
    with _tm_lock:
        data = _tm_load_unlocked()
    out = []
    for p in data["projects"]:
        if p.get("status") == "archived":
            continue
        for t in p.get("tasks", []):
            if t.get("assignee_id") != cid:
                continue
            out.append({
                "id": t["id"], "title": t.get("title", ""), "description": t.get("description", ""),
                "priority": t.get("priority", "medium"), "status": t.get("status", "todo"),
                "due": t.get("due", ""), "note": t.get("note", ""),
                "created": t.get("created"), "updated": t.get("updated"),
                "completed_at": t.get("completed_at"),
                "project_id": p["id"], "project_name": p.get("name", ""),
                "project_color": p.get("color", _TM_DEFAULT_COLOR),
                "project_status": p.get("status", "active"),
            })
    return jsonify({"ok": True, "is_client": True, "username": client.get("username", ""), "tasks": out})


@app.route("/api/my_tasks/<pid>/<tid>", methods=["POST"])
def api_my_task_update(pid, tid):
    """A client may change the status of, or leave a note on, their OWN tasks."""
    cid = get_current_client_id()
    client = get_client_by_id(cid) if cid else None
    if not client:
        return jsonify({"ok": False, "msg": "Client not identified"}), 403
    body = request.get_json(silent=True) or {}
    status = body.get("status")
    if status is not None and status not in _TM_TASK_STATUSES:
        return jsonify({"ok": False, "msg": "Invalid status"}), 400
    note = body.get("note")
    if status is None and note is None:
        return jsonify({"ok": False, "msg": "Nothing to update"}), 400
    username = client.get("username", "")
    now = _tm_now()
    with _tm_lock:
        data = _tm_load_unlocked()
        proj = _tm_find_project(data, pid)
        task = _tm_find_task(proj, tid) if proj else None
        if not task or task.get("assignee_id") != cid or proj.get("status") == "archived":
            return jsonify({"ok": False, "msg": "Task not found"}), 404
        if status is not None and status != task.get("status"):
            _tm_set_status(task, status, username, now)
            _tm_add_event(data, proj, task, "status", username, False, now)
        if note is not None:
            new_note = _tm_str(note, 500)
            if new_note != task.get("note", ""):
                task["note"] = new_note
                task["updated"] = now
                if new_note:
                    _tm_add_event(data, proj, task, "note", username, False, now, note=new_note)
        proj["updated"] = now
        if not _tm_write_unlocked(data):
            return jsonify({"ok": False, "msg": "Failed to save"}), 500
        title, pname, st = task.get("title", ""), proj.get("name", ""), task.get("status")
    if status is not None:
        log_activity(f"Task {st}", f"{pname} / {title}")
    return jsonify({"ok": True})


# -----------------------------
# Activity log API + page (admin only)
# -----------------------------
@app.route('/api/activity_log', methods=['GET'])
@login_required
def api_get_activity_log():
    try:
        return jsonify({"ok": True, "entries": get_activity_log(), "max_entries": MAX_ACTIVITY_LOG_ENTRIES})
    except Exception as e:
        return jsonify({"ok": False, "msg": str(e)}), 500

@app.route('/api/activity_log', methods=['DELETE'])
@login_required
def api_clear_activity_log():
    ok = clear_activity_log()
    return jsonify({"ok": ok})

@app.route('/activity_log')
def activity_log_page():
    if not is_logged_in():
        return redirect('/')
    return render_template_string(ACTIVITY_LOG_PAGE_HTML)

# ===================== NETWORK Mode and Status API =====================
_actual_network_mode = None

def get_network_status():
    ip = None
    status = 'disconnected'
    actual_mode = 'hotspot'
    try:
        rc, out = run_cmd_out("ip -4 addr show wlan0 | grep inet", timeout=5)
        if rc == 0 and out:
            parts = out.strip().split()
            if len(parts) >= 2:
                ip = parts[1].split('/')[0]
                status = 'connected'
    except Exception:
        pass
    try:
        rc, out = run_cmd_out(f"nmcli connection show --active | grep -q '{HOTSPOT_CONNECTION_NAME}'", timeout=5)
        if rc == 0:
            actual_mode = 'hotspot'
        else:
            rc, out = run_cmd_out("nmcli connection show --active | grep -E 'wifi|802-11-wireless' | grep -v '{HOTSPOT_CONNECTION_NAME}'", timeout=5)
            if rc == 0:
                actual_mode = 'wifi'
            else:
                actual_mode = 'disconnected'
    except Exception:
        pass
    if not ip and actual_mode != 'hotspot':
        try:
            rc, out = run_cmd_out("ip -4 addr show wlan0 | grep inet", timeout=5)
            if rc == 0 and out:
                parts = out.strip().split()
                if len(parts) >= 2:
                    ip = parts[1].split('/')[0]
                    status = 'connected'
        except:
            pass
    if not ip:
        status = 'disconnected'
    if ip:
        status = 'connected'
    if actual_mode == 'disconnected' and ip:
        actual_mode = 'unknown'
    return {
        'ip': ip,
        'status': status,
        'actual_mode': actual_mode
    }

@app.route('/api/network_status')
def api_network_status():
    status = get_network_status()
    s = load_settings()
    desired_mode = s.get('network_mode', 'hotspot')
    return jsonify({
        'ok': True,
        'desired_mode': desired_mode,
        'actual_mode': status['actual_mode'],
        'ip': status['ip'],
        'status': status['status']
    })

@app.route('/api/wifi_scan')
def api_wifi_scan():
    if not is_logged_in():
        return jsonify({"ok": False, "msg": "Not logged in"}), 403
    try:
        rc, out = run_cmd_out(f"sudo nmcli -t -f SSID,SIGNAL device wifi list ifname {shlex.quote(WIFI_INTERFACE)}", timeout=30)
        if rc != 0:
            return jsonify({"ok": False, "msg": "Scan failed", "detail": out}), 500
        networks = []
        for line in out.splitlines():
            line = line.strip()
            if not line:
                continue
            parts = line.split(':')
            if len(parts) >= 2:
                ssid = parts[0].strip()
                signal = parts[1].strip()
                if ssid and signal:
                    try:
                        signal_int = int(signal)
                    except:
                        signal_int = 0
                    networks.append({'ssid': ssid, 'signal': signal_int})
        unique = {}
        for n in networks:
            ssid = n['ssid']
            if ssid not in unique or n['signal'] > unique[ssid]['signal']:
                unique[ssid] = n
        networks = sorted(unique.values(), key=lambda x: -x['signal'])
        return jsonify({"ok": True, "networks": networks})
    except Exception as e:
        return jsonify({"ok": False, "msg": str(e)}), 500

@app.route('/api/settings/network', methods=['POST'])
@login_required
def api_settings_network():
    data = request.get_json(force=True) or {}
    network_mode = data.get('network_mode')
    wifi_ssid = data.get('wifi_ssid', '').strip()
    wifi_psk = data.get('wifi_psk', '')
    if network_mode not in ('hotspot', 'wifi'):
        return jsonify({"ok": False, "msg": "Invalid network_mode"}), 400
    if network_mode == 'wifi' and not wifi_ssid:
        return jsonify({"ok": False, "msg": "Wi-Fi SSID is required"}), 400
    s = load_settings()
    s['network_mode'] = network_mode
    s['wifi_ssid'] = wifi_ssid
    s['wifi_psk'] = wifi_psk
    save_settings(s)
    ok, msg = apply_network_mode_from_settings(s)
    if not ok:
        return jsonify({"ok": False, "msg": msg}), 500
    return jsonify({"ok": True, "msg": "Network settings applied successfully"})

def apply_network_mode_from_settings(s=None):
    if s is None:
        s = load_settings()
    mode = s.get('network_mode', 'hotspot')
    global _actual_network_mode
    if mode == 'hotspot':
        ssid = s.get('hotspot_ssid', DEFAULT_SETTINGS['hotspot_ssid'])
        psk = s.get('hotspot_psk', DEFAULT_SETTINGS['hotspot_psk'])
        ok, msg = apply_hotspot_settings(ssid, psk)
        if ok:
            _actual_network_mode = 'hotspot'
        return ok, msg
    else:
        wifi_ssid = s.get('wifi_ssid', '')
        wifi_psk = s.get('wifi_psk', '')
        if not wifi_ssid:
            return apply_network_mode_from_settings({**s, 'network_mode': 'hotspot'})
        bring_down_hotspot()
        ok, msg = connect_to_wifi(wifi_ssid, wifi_psk, timeout=30)
        if ok:
            _actual_network_mode = 'wifi'
            return True, "Wi-Fi connected"
        else:
            print("[NET] Wi-Fi connection failed, falling back to hotspot")
            ssid = s.get('hotspot_ssid', DEFAULT_SETTINGS['hotspot_ssid'])
            psk = s.get('hotspot_psk', DEFAULT_SETTINGS['hotspot_psk'])
            ok_hot, msg_hot = apply_hotspot_settings(ssid, psk)
            if ok_hot:
                _actual_network_mode = 'hotspot'
                return False, f"Wi-Fi connection failed, fallback to hotspot: {msg}"
            else:
                _actual_network_mode = 'disconnected'
                return False, f"Wi-Fi failed and hotspot fallback failed: {msg_hot}"

# -----------------------------
# Personal Assistant (assistant.py must sit next to this file)
# -----------------------------
try:
    import assistant
    assistant.init_assistant(app, globals())
except Exception as _asst_err:
    _ota_rollback_if_pending("assistant: %r" % (_asst_err,))
    raise

# ---------------------------------------------------------------------------
# Video / Audio conference (videocall.py must sit next to this file).
# Isolated module: own routes (/api/call/*), own settings file, own UI injection.
# If anything fails here, the rest of the app is unaffected.
# ---------------------------------------------------------------------------
try:
    import videocall
    videocall.init_videocall(app, globals())
except Exception as _call_err:
    _ota_rollback_if_pending("videocall: %r" % (_call_err,))
    print("[CALL] videocall disabled:", _call_err)

try:
    import pwa
    pwa.init_pwa(app, globals())
except Exception as _pwa_err:
    _ota_rollback_if_pending("pwa: %r" % (_pwa_err,))
    print("[PWA] disabled:", _pwa_err)

# ---------------------------------------------------------------------------
# Text messenger (chat.py must sit next to this file): admin <-> users, groups,
# user <-> user (with admin permission). Own routes (/api/chat/*, /chat/*), own
# SQLite database (chat.db), own UI + local/device notifications.
# If anything fails here, the rest of the app is unaffected.
# ---------------------------------------------------------------------------
try:
    import chat
    chat.init_chat(app, globals())
except Exception as _chat_err:
    _ota_rollback_if_pending("chat: %r" % (_chat_err,))
    print("[CHAT] disabled:", _chat_err)
# -----------------------------
# main
# -----------------------------
if __name__ == "__main__":
    print("[START] USB Web Manager آماده اجراست")
    extra.verify_serial()
    if not os.path.exists(SETTINGS_FILE):
        save_settings(DEFAULT_SETTINGS.copy())
    try:
        ok, msg = apply_network_mode_from_settings()
        if ok:
            print("[NET] Network mode applied successfully:", msg)
        else:
            print("[NET] Network mode apply had issues:", msg)
    except Exception as e:
        print("[NET] Exception while applying network mode:", e)
    _update_confirm_boot()
    detect_and_mount_usb()
