# -*- coding: utf-8 -*-
"""
eleXify / Byte Box  -  Personal Assistant  (assistant.py)
=========================================================

دستیار شخصی برای Byte Box. به‌جای گشتن بین تنظیمات و پوشه‌ها، کاربر کاری را
انتخاب می‌کند (یا می‌نویسد)، دستیار اطلاعات لازم را مرحله‌به‌مرحله می‌پرسد،
خلاصه را نشان می‌دهد، تایید می‌گیرد و کار را انجام می‌دهد.

اصول طراحی
----------
1. دستیار هیچ دسترسی اضافه‌ای ندارد. هر کار از طریق «همان APIهای برنامه» و با
   «همان کوکی نشست کاربر» اجرا می‌شود (Flask test client). بنابراین تمام
   بررسی‌های موجود (ادمین/کلاینت، allow_* ها، پوشه‌های محدود، مهمان، لاگ فعالیت،
   حفاظت مسیر) دقیقا مثل رابط اصلی اعمال می‌شود.
2. روی دستیار هم دسترسی‌ها را «از قبل» بررسی می‌کند تا گزینه‌های غیرمجاز را
   غیرفعال نشان بدهد و دلیلش را بگوید.
3. هر تغییری قبل از اجرا خلاصه + تایید (توکن یک‌بارمصرف) می‌گیرد؛ کارهای
   خطرناک (حذف، رمز، شبکه، مهمان، آپدیت ...) تایید قرمز و هشدار دارند.
4. هیچ مدل هوش مصنوعی خارجی لازم نیست (کاملا آفلاین؛ مناسب Raspberry Pi).
   فهم متن با کلیدواژه/الگو انجام می‌شود (فارسی و انگلیسی) و همه‌چیز دکمه‌ای هم هست.
5. رمزها هرگز در لاگ/تاریخچه‌ی دستیار ذخیره یا نمایش داده نمی‌شوند.

نصب: دو خط در انتهای فایل اصلی (قبل از  if __name__ == "__main__":)
    import assistant
    assistant.init_assistant(app, globals())
"""
import re
import time
import json
import hashlib
import secrets
import threading
import unicodedata
import datetime
from collections import deque
from urllib.parse import urlparse

from flask import request, jsonify, Response, session

# ----------------------------------------------------------------------------
# globals injected by init_assistant()
# ----------------------------------------------------------------------------
_NS = {}          # live view of the main program's globals()
_APP = None
_tl = threading.local()

ASSISTANT_VERSION = "1.0"
STATE_TTL = 30 * 60           # idle conversation lifetime (seconds)
MAX_STATES = 60               # memory cap (Pi Zero W friendly)
CONFIRM_TTL = 5 * 60
RATE_LIMIT = 90               # messages / minute / user
PAGE_SIZE = 30


def N(name):
    """Look up something from the main program (function or global)."""
    return _NS[name]


def L(fa, en):
    """Localized text: Persian or English depending on the current request."""
    return fa if getattr(_tl, "lang", "fa") == "fa" else en


class AErr(Exception):
    """Friendly, user-facing error (never a crash)."""


# ----------------------------------------------------------------------------
# text normalization / parsing helpers
# ----------------------------------------------------------------------------
_AR = str.maketrans({"ي": "ی", "ك": "ک", "ة": "ه", "ۀ": "ه", "أ": "ا", "إ": "ا", "ؤ": "و"})
_DIG = str.maketrans("۰۱۲۳۴۵۶۷۸۹٠١٢٣٤٥٦٧٨٩", "01234567890123456789")


def norm(s):
    s = unicodedata.normalize("NFKC", str(s or "")).translate(_AR).translate(_DIG)
    s = s.replace("\u200c", " ").replace("\u200f", "").replace("\u200e", "")
    s = re.sub(r"[\u064b-\u065f\u0670]", "", s)
    s = s.lower()
    return re.sub(r"\s+", " ", s).strip()


def digits(s):
    return str(s or "").translate(_DIG)


def _j2g(jy, jm, jd):
    """Jalali -> Gregorian (standard algorithm)."""
    jy -= 979
    jm -= 1
    jd -= 1
    j_days = [31, 31, 31, 31, 31, 31, 30, 30, 30, 30, 30, 29]
    g_days = [31, 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31]
    j_day_no = 365 * jy + (jy // 33) * 8 + ((jy % 33 + 3) // 4)
    for i in range(jm):
        j_day_no += j_days[i]
    j_day_no += jd
    g_day_no = j_day_no + 79
    gy = 1600 + 400 * (g_day_no // 146097)
    g_day_no %= 146097
    leap = True
    if g_day_no >= 36525:
        g_day_no -= 1
        gy += 100 * (g_day_no // 36524)
        g_day_no %= 36524
        if g_day_no >= 365:
            g_day_no += 1
        else:
            leap = False
    gy += 4 * (g_day_no // 1461)
    g_day_no %= 1461
    if g_day_no >= 366:
        leap = False
        g_day_no -= 1
        gy += g_day_no // 365
        g_day_no %= 365
    i = 0
    while g_day_no >= g_days[i] + (1 if (i == 1 and leap) else 0):
        g_day_no -= g_days[i] + (1 if (i == 1 and leap) else 0)
        i += 1
    return gy, i + 1, g_day_no + 1


def parse_date(text):
    """'' -> ''. Accepts YYYY-MM-DD, Jalali 14xx/MM/DD, today/tomorrow/امروز/فردا/پس‌فردا,
    '+N' or 'N days/روز'. Returns ISO string or raises AErr."""
    raw = norm(text)
    if not raw or raw in ("-", "ندارد", "none", "no", "بدون"):
        return ""
    today = datetime.date.today()
    rel = {"today": 0, "امروز": 0, "tomorrow": 1, "فردا": 1, "پس فردا": 2, "پسفردا": 2}
    if raw in rel:
        return (today + datetime.timedelta(days=rel[raw])).isoformat()
    m = re.match(r"^\+?(\d{1,3})\s*(days?|روز)?(?:\s*(?:دیگه|دیگر|later))?$", raw)
    if m and (raw.startswith("+") or m.group(2)):
        return (today + datetime.timedelta(days=int(m.group(1)))).isoformat()
    m = re.match(r"^(\d{4})[-/.](\d{1,2})[-/.](\d{1,2})$", raw)
    if m:
        y, mo, d = int(m.group(1)), int(m.group(2)), int(m.group(3))
        try:
            if y < 1700:                       # Jalali
                y, mo, d = _j2g(y, mo, d)
            return datetime.date(y, mo, d).isoformat()
        except ValueError:
            pass
    raise AErr(L("تاریخ را مثل 2026-03-15 یا 1405/01/25 یا «فردا» یا «+7» بنویس.",
                 "Write the date like 2026-03-15, or 'tomorrow', or '+7' (days from now)."))


def fmt_size(b):
    try:
        b = float(b)
    except Exception:
        return "?"
    for u in ("B", "KB", "MB", "GB", "TB"):
        if b < 1024:
            return ("%d %s" % (b, u)) if u == "B" else ("%.1f %s" % (b, u))
        b /= 1024.0
    return "%.1f PB" % b


def fmt_ts(ts):
    try:
        return time.strftime("%Y-%m-%d %H:%M", time.localtime(float(ts)))
    except Exception:
        return ""


def short(s, n=60):
    s = str(s or "")
    return s if len(s) <= n else s[: n - 1] + "…"


def extract_name(text):
    """Pull a likely name out of a free-text request: "ali", «ali», به اسم ali, named ali."""
    m = re.search(r"[\"“«'‘]([^\"”»'’]{1,80})[\"”»'’]", text or "")
    if m and m.group(1).strip():
        return m.group(1).strip()
    m = re.search(r"(?:به اسم|با اسم|اسمش|اسم|نام|named|called|name)\s*[:：]?\s*([^\s,،.؛;]+)", text or "", re.I)
    if m:
        return m.group(1).strip()
    return None


# ----------------------------------------------------------------------------
# validation helpers
# ----------------------------------------------------------------------------
_BAD_NAME_CHARS = re.compile(r'[\x00-\x1f<>:"|?*\\/]')
_RESERVED_SUFFIX = (".upload", ".progress", ".uploaded")


def valid_name(name, what=None):
    n = str(name or "").strip()
    if not n:
        raise AErr(L("نام نمی‌تواند خالی باشد.", "The name cannot be empty."))
    if len(n) > 200:
        raise AErr(L("نام خیلی طولانی است (حداکثر ۲۰۰ نویسه).", "Name too long (max 200 characters)."))
    if n in (".", "..") or n.endswith(".") or _BAD_NAME_CHARS.search(n):
        raise AErr(L('نام نباید شامل / \\ : * ? " < > | یا نقطه‌ی پایانی باشد.',
                     'The name must not contain / \\ : * ? " < > | or end with a dot.'))
    if n.lower().endswith(_RESERVED_SUFFIX):
        raise AErr(L("پسوندهای .upload / .progress / .uploaded برای خود برنامه رزرو است و ممکن است فایل پاک شود.",
                     "The suffixes .upload / .progress / .uploaded are reserved by the system."))
    return n


def jn(p, n):
    return ("/" + n) if p in ("", "/") else p.rstrip("/") + "/" + n


def parent_of(p):
    parts = [x for x in str(p).split("/") if x]
    return "/" + "/".join(parts[:-1]) if len(parts) > 1 else "/"


def base_of(p):
    parts = [x for x in str(p).split("/") if x]
    return parts[-1] if parts else "/"


# ----------------------------------------------------------------------------
# bridge to the main program (everything is executed AS the logged-in user)
# ----------------------------------------------------------------------------
_SERVER_FA = [   # (lower-case fragment of the app's English message, Persian text) - most specific first
    ("a file with this name already exists", "فایلی با همین نام از قبل وجود دارد."),
    ("choose a folder before enabling guest", "قبل از فعال کردن مهمان باید یک پوشه انتخاب کنی."),
    ("choose one of your assigned folders first", "اول یکی از پوشه‌های اختصاصی خودت را باز کن."),
    ("chunk out of sequence", "ترتیب بخش‌های آپلود به هم خورد؛ آپلود را دوباره شروع کن."),
    ("client not found", "این عضو پیدا نشد."),
    ("client not identified", "هویت کاربر مشخص نیست؛ دوباره وارد شو."),
    ("credentials updated", "اطلاعات ورود تغییر کرد؛ دوباره وارد شو."),
    ("download disabled", "دانلود برای شما غیرفعال است."),
    ("failed to save settings", "ذخیره‌ی تنظیمات ناموفق بود."),
    ("failed to save", "ذخیره‌سازی ناموفق بود."),
    ("folder does not exist", "این پوشه وجود ندارد."),
    ("folder not found", "پوشه پیدا نشد."),
    ("guest access is disabled", "دسترسی مهمان غیرفعال است."),
    ("hotspot password must be at least 8", "رمز هات‌اسپات باید حداقل ۸ نویسه باشد."),
    ("invalid assignees", "مسئول(های) انتخاب‌شده معتبر نیستند."),
    ("invalid chunk parameters", "پارامترهای آپلود نامعتبر است."),
    ("invalid credentials", "نام کاربری یا رمز اشتباه است."),
    ("invalid dir", "مسیر نامعتبر است."),
    ("invalid due date", "تاریخ موعد نامعتبر است."),
    ("invalid filename", "نام فایل نامعتبر است."),
    ("invalid folder path", "مسیر پوشه نامعتبر است."),
    ("invalid network_mode", "حالت شبکه نامعتبر است."),
    ("invalid priority", "اولویت نامعتبر است."),
    ("invalid status", "وضعیت نامعتبر است."),
    ("missing chunk parameters", "پارامترهای آپلود ناقص است."),
    ("missing credentials", "نام کاربری و رمز لازم است."),
    ("missing done", "درخواست ناقص است."),
    ("missing update_url", "آدرس به‌روزرسانی تنظیم نشده است."),
    ("missing upload_id", "شناسه‌ی آپلود ناقص است."),
    ("network settings applied", "تنظیمات شبکه اعمال شد."),
    ("no usb mounted", "فلش/حافظه‌ی USB متصل نیست."),
    ("no items selected", "هیچ موردی انتخاب نشده است."),
    ("nothing to update", "چیزی برای به‌روزرسانی نیست."),
    ("password cannot be empty", "رمز نمی‌تواند خالی باشد."),
    ("password must be at least 8", "رمز باید حداقل ۸ نویسه باشد."),
    ("project limit reached", "به سقف تعداد پروژه رسیده‌ای."),
    ("project not found", "پروژه پیدا نشد."),
    ("scan failed", "جستجوی وای‌فای ناموفق بود."),
    ("search disabled", "جستجو برای شما غیرفعال است."),
    ("selected folder does not exist", "پوشه‌ی انتخابی روی فلش وجود ندارد."),
    ("storage is not available", "حافظه در دسترس نیست."),
    ("task limit reached", "به سقف تعداد تسک این پروژه رسیده‌ای."),
    ("task not found", "تسک پیدا نشد."),
    ("task title is required", "عنوان تسک لازم است."),
    ("too many failed attempts", "تلاش‌های ناموفق زیاد؛ کمی بعد دوباره امتحان کن."),
    ("unauthorized", "نشست شما معتبر نیست؛ دوباره وارد شوید."),
    ("not logged in", "نشست شما معتبر نیست؛ دوباره وارد شوید."),
    ("unknown client", "عضو ناشناس."),
    ("unknown or already finished upload", "جلسه‌ی آپلود وجود ندارد یا تمام شده است."),
    ("unknown or expired upload", "جلسه‌ی آپلود منقضی شده؛ آپلود را دوباره شروع کن."),
    ("unsupported request format", "قالب درخواست پشتیبانی نمی‌شود."),
    ("update applied", "به‌روزرسانی انجام شد؛ دستگاه در حال ریستارت است."),
    ("no update", "نسخه‌ی جدیدی وجود ندارد."),
    ("upload disabled", "آپلود برای شما غیرفعال است."),
    ("upload session is no longer active", "جلسه‌ی آپلود دیگر فعال نیست."),
    ("username already exists", "این نام کاربری قبلا استفاده شده است."),
    ("username and password required", "نام کاربری و رمز لازم است."),
    ("username cannot be empty", "نام کاربری نمی‌تواند خالی باشد."),
    ("wi-fi ssid is required", "نام وای‌فای لازم است."),
    ("upload failed", "آپلود ناموفق بود."),
    ("rename disabled", "تغییر نام برای شما غیرفعال است."),
    ("delete disabled", "حذف برای شما غیرفعال است."),
    ("create folder disabled", "ساخت پوشه برای شما غیرفعال است."),
    ("mkdir disabled", "ساخت پوشه برای شما غیرفعال است."),
    ("not found", "پیدا نشد."),
]


def fa_text(msg):
    """Translate a known English message coming from the main program (Persian mode only)."""
    low = str(msg or "").lower()
    for key, fa in _SERVER_FA:
        if key in low:
            return fa
    return None


def _server_msg(status, data):
    if isinstance(data, dict):
        m = data.get("msg") or data.get("message") or ""
        if data.get("detail"):
            m = (m + " " + str(data["detail"])).strip()
    else:
        m = str(data or "").strip()
    if not m:
        m = "HTTP %s" % status
    if getattr(_tl, "lang", "fa") == "fa":
        fa = fa_text(m)
        if fa:
            return fa
        return "خطای سیستم (%s): %s" % (status, short(m, 160))
    return short(m, 300)


def api(method, path, params=None, body=None, binary=False):
    """Call an existing route as the CURRENT user (same cookie/session/IP)."""
    c = _APP.test_client(use_cookies=False)
    headers = {
        "Cookie": request.headers.get("Cookie", ""),
        "X-Client-Time": request.headers.get("X-Client-Time") or str(int(time.time() * 1000)),
    }
    kw = dict(method=method, headers=headers, query_string=params or None,
              environ_base={"REMOTE_ADDR": request.remote_addr or "127.0.0.1"})
    if body is not None:
        kw["json"] = body
    resp = c.open(path, **kw)
    if binary:
        return resp.status_code, resp
    data = resp.get_json(silent=True)
    if data is None:
        data = resp.get_data(as_text=True)
    return resp.status_code, data


def api_ok(method, path, params=None, body=None):
    status, data = api(method, path, params=params, body=body)
    bad = status >= 400 or (isinstance(data, dict) and data.get("ok") is False)
    if bad:
        raise AErr(_server_msg(status, data))
    return data


# ----------------------------------------------------------------------------
# identity / permissions
# ----------------------------------------------------------------------------
PERM_LABELS = {
    "allow_delete": ("حذف فایل/پوشه", "Delete files/folders"),
    "allow_rename": ("تغییر نام", "Rename"),
    "allow_upload": ("آپلود", "Upload"),
    "allow_download": ("دانلود", "Download"),
    "allow_mkdir": ("ساخت پوشه", "Create folders"),
    "allow_multiselect": ("انتخاب چندتایی", "Multi-select"),
    "allow_search": ("جستجو", "Search"),
    "allow_show_files_when_download_disabled": ("نمایش فایل‌ها وقتی دانلود غیرفعال است",
                                                "Show files when download is off"),
}
PERM_PRESETS = {
    "full": {k: True for k in PERM_LABELS},
    "view": {"allow_delete": False, "allow_rename": False, "allow_upload": False, "allow_download": True,
             "allow_mkdir": False, "allow_multiselect": True, "allow_search": True,
             "allow_show_files_when_download_disabled": True},
    "viewupload": {"allow_delete": False, "allow_rename": False, "allow_upload": True, "allow_download": True,
                   "allow_mkdir": True, "allow_multiselect": True, "allow_search": True,
                   "allow_show_files_when_download_disabled": True},
    "inherit": {},
}


def plabel(k):
    fa, en = PERM_LABELS.get(k, (k, k))
    return L(fa, en)


def identity():
    try:
        if N("is_logged_in")():
            s = N("load_settings")()
            return {"role": "admin", "id": "admin", "name": s.get("admin_user") or "admin"}
        cid = N("get_current_client_id")()
        if cid:
            cd = N("get_client_by_id")(cid)
            if cd:
                return {"role": "client", "id": cid, "name": cd.get("username", "")}
    except Exception:
        pass
    return None


def storage_root():
    try:
        return N("get_effective_mount_root")()
    except Exception:
        return None


def is_virtual_root(root):
    try:
        return bool(root) and N("is_client_virtual_root")(root)
    except Exception:
        return False


class Ctx:
    def __init__(self, st, ident):
        self.st = st
        self.ident = ident
        self.d = st["data"]
        self.is_admin = ident["role"] == "admin"
        eff = N("get_effective_settings")()
        self.perms = {k: bool(eff.get(k, True)) for k in N("PERMISSION_KEYS")}


# ---- availability checks (return None when OK, or a reason string) ----------
def req_admin(c):
    return None if c.is_admin else L("این بخش فقط برای مدیر (ادمین) است.", "Admin only.")


def req_client(c):
    return None if not c.is_admin else L("این بخش مخصوص کاربران (کلاینت) است؛ مدیر از «پروژه‌ها و وظایف» استفاده کند.",
                                         "Client accounts only; admins use Projects & Tasks.")


def req_storage(c):
    if storage_root():
        return None
    return L("فلش/حافظه متصل نیست (یا پوشه‌های مجاز شما در دسترس نیستند).",
             "No USB storage is available (or your assigned folders are missing).")


def req_perm(key):
    def f(c):
        if c.perms.get(key, True):
            return None
        if c.is_admin:
            return L("این قابلیت در «تنظیمات عمومی دسترسی» غیرفعال شده است.", "Disabled in the global permission settings.")
        return L("مدیر این دسترسی را برای حساب شما غیرفعال کرده است.", "The admin has disabled this permission for your account.")
    return f


def allof(*fns):
    def f(c):
        for fn in fns:
            r = fn(c)
            if r:
                return r
        return None
    return f


# ----------------------------------------------------------------------------
# conversation state
# ----------------------------------------------------------------------------
_STATES = {}
_STATES_LOCK = threading.Lock()
_RATE = {}
_RATE_LOCK = threading.Lock()


def _owner_key(ident):
    return ident["role"] + ":" + ident["id"]


def get_state(cid, ident):
    now = time.time()
    cid = re.sub(r"[^A-Za-z0-9_\-]", "", str(cid or ""))[:40] or secrets.token_urlsafe(10)
    with _STATES_LOCK:
        for k in [k for k, v in _STATES.items() if now - v["ts"] > STATE_TTL]:
            _STATES.pop(k, None)
        st = _STATES.get(cid)
        if st is None or st["owner"] != _owner_key(ident):
            if len(_STATES) >= MAX_STATES:
                oldest = min(_STATES, key=lambda k: _STATES[k]["ts"])
                _STATES.pop(oldest, None)
            st = {"id": cid, "owner": _owner_key(ident), "ts": now, "lang": "fa"}
            _reset_flow(st)
            _STATES[cid] = st
        st["ts"] = now
        return st


def _reset_flow(st):
    st.update({"skill": None, "step": None, "data": {}, "trail": [], "nav": {}, "pending": None, "cache": {}})


def _rate_ok(key):
    now = time.time()
    with _RATE_LOCK:
        dq = _RATE.setdefault(key, deque())
        while dq and now - dq[0] > 60:
            dq.popleft()
        if len(dq) >= RATE_LIMIT:
            return False
        dq.append(now)
        return True


# ----------------------------------------------------------------------------
# skill registry + step builders
# ----------------------------------------------------------------------------
SKILLS = {}
ORDER = []
GROUPS = [
    ("files", "📁", ("فایل‌ها و پوشه‌ها", "Files & folders")),
    ("me", "👤", ("حساب و کارهای من", "My account & tasks")),
    ("clients", "👥", ("اعضا (کلاینت‌ها)", "Members (clients)")),
    ("projects", "📊", ("پروژه‌ها و وظایف", "Projects & tasks")),
    ("settings", "⚙️", ("تنظیمات", "Settings")),
    ("system", "🛠", ("سیستم", "System")),
]


def tx(x, c=None):
    if callable(x):
        x = x(c)
    if isinstance(x, tuple):
        return L(*x)
    return "" if x is None else str(x)


def skill(sid, group, title, desc, icon="•", kw=None, need=None, steps=None, summary=None,
          risk="none", extract=None):
    def deco(run):
        role = "admin" if need is req_admin else ("client" if need is req_client else None)
        SKILLS[sid] = dict(id=sid, group=group, title=title, desc=desc, icon=icon, kw=kw or [],
                           need=need or (lambda c: None), steps=steps or [], summary=summary,
                           risk=risk, extract=extract, run=run, role=role)
        ORDER.append(sid)
        return run
    return deco


def S(name, kind, prompt, **kw):
    d = dict(name=name, kind=kind, prompt=prompt)
    d.update(kw)
    return d


def O(value, label, hint="", **kw):
    d = {"value": value, "label": label, "hint": hint}
    d.update(kw)
    return d


def out(st, msgs=None, inp=None, actions=None):
    return {"ok": True, "cid": st["id"], "messages": msgs or [], "input": inp, "actions": actions or []}


def M(text, kind="info"):
    return {"role": "bot", "text": text, "kind": kind}


# ----------------------------------------------------------------------------
# intent matching (fa + en)
# ----------------------------------------------------------------------------
def _rx(words, prefix_only=True):
    body = "|".join(words)
    return r"(?<!\w)(?:%s)" % body if prefix_only else r"(?<!\w)(?:%s)(?!\w)" % body


N_CLIENT = _rx(["عضو", "کاربر", "کلاینت", "اکانت", "یوزر", "client", "user", "member", "account"])
N_PROJECT = _rx(["پروژه", "project"])
N_TASK = _rx(["تسک", "وظیف", "وظایف", "task", "todo", "to-do"]) + "|" + _rx(["کار", "کارها", "کارهای", "کارام", "کارهام"], False)
N_FOLDER = _rx(["پوشه", "فولدر", "دایرکتوری", "folder", "directory", "dir"])
N_FILE = _rx(["فایل", "عکس", "فیلم", "file", "photo", "video", "document", "سند"])
V_NEW = _rx(["جدید", "بساز", "ساخت", "ایجاد", "اضافه", "افزودن", "ثبت", "new", "add", "create", "make", "register"])
V_DEL = _rx(["حذف", "پاک", "دلیت", "از بین", "delete", "remove", "erase", "trash"])
V_EDIT = _rx(["ویرایش", "تغییر", "عوض", "اصلاح", "edit", "change", "update", "modify", "set "])
V_LIST = _rx(["لیست", "فهرست", "نمایش", "نشون", "نشان", "ببین", "چی دارم", "show", "list", "view", "see", "display", "what"])
V_REN = _rx(["تغییر نام", "تغییر اسم", "اسم.*عوض", "نام.*عوض", "rename"])
V_UP = _rx(["آپلود", "اپلود", "بارگذاری", "بارگزاری", "upload", "send file"])
V_DOWN = _rx(["دانلود", "بگیر", "download", "get file"])
V_SEARCH = _rx(["جستجو", "جست و جو", "سرچ", "پیدا", "search", "find", "look for"])


def match_intent(text):
    """Returns (best_skill_id | None, verb_only_hint | None)."""
    t = norm(text)
    if not t:
        return None, None
    best, best_score = None, 0
    for sid in ORDER:
        for combo in SKILLS[sid]["kw"]:
            if isinstance(combo, str):
                combo = (combo,)
            score, ok = 0, True
            for pat in combo:
                if re.search(pat, t):
                    score += 10 + len(pat) // 40
                else:
                    ok = False
                    break
            if ok and score > best_score:
                best, best_score = sid, score
    if best:
        return best, None
    verb_map = [(V_DEL, "delete"), (V_NEW, "create"), (V_EDIT, "edit"), (V_LIST, "list")]
    for pat, name in verb_map:
        if re.search(pat, t):
            return None, name
    return None, None


VERB_HINTS = {
    "delete": ["files.delete", "clients.delete", "projects.delete", "tasks.delete", "log.clear"],
    "create": ["files.mkdir", "files.upload", "clients.create", "projects.create", "tasks.create"],
    "edit": ["files.rename", "clients.edit", "projects.edit", "tasks.update", "settings.perms"],
    "list": ["files.browse", "clients.list", "projects.overview", "tasks.list", "me.tasks"],
}

CANCEL_WORDS = {"لغو", "انصراف", "cancel", "stop", "بیخیال", "ولش کن", "نه ممنون"}
BACK_WORDS = {"برگشت", "قبلی", "بازگشت", "back", "previous"}
MENU_WORDS = {"منو", "منوی اصلی", "menu", "home", "شروع", "start", "سلام", "hi", "hello", "درود", "خانه"}
YES_WORDS = {"بله", "اره", "آره", "ارع", "yes", "y", "ok", "okay", "تایید", "تأیید", "باشه", "درسته", "موافقم"}
NO_WORDS = {"نه", "خیر", "no", "n", "نخیر", "نمیخوام"}


# ============================================================================
# FILE BROWSER STEP (server-driven folder/file picker, permission aware)
# ============================================================================
def _ls(path):
    """List a folder of the current user's effective root (via /api/list)."""
    status, data = api("GET", "/api/list", params={"dir": path})
    if status != 200 or not isinstance(data, dict):
        raise AErr(L("نتوانستم این پوشه را بخوانم.", "Could not read this folder."))
    ents = [e for e in data.get("entries", []) if not str(e.get("name", "")).endswith(".uploaded")]
    ents.sort(key=lambda e: (not e.get("isdir"), str(e.get("name", "")).casefold()))
    return ents, data


def _entry_exists(path, name):
    ents, _ = _ls(path)
    low = name.casefold()
    for e in ents:
        if str(e["name"]).casefold() == low:
            return e
    return None


def _bmode(c, step):
    m = step.get("mode", "item")
    m = m(c) if callable(m) else m
    if m == "pick":
        m = "items" if c.perms.get("allow_multiselect") else "item"
    return m


def _nav(c, step):
    nav = c.st["nav"].get(step["name"])
    if nav is None:
        start = "/"
        if step.get("start"):
            start = step["start"](c) or "/"
        sel = list(step["initial"](c)) if step.get("initial") else []
        nav = {"path": start, "page": 0, "sel": sel}
        c.st["nav"][step["name"]] = nav
    return nav


def browse_render(c, step):
    mode = _bmode(c, step)
    nav = _nav(c, step)
    try:
        ents, info = _ls(nav["path"])
    except AErr:
        nav["path"], nav["page"] = "/", 0
        ents, info = _ls("/")
    path = nav["path"]
    folders_only = mode in ("folder", "folders")
    show = [e for e in ents if (e.get("isdir") or not folders_only)]
    pages = max(1, (len(show) + PAGE_SIZE - 1) // PAGE_SIZE)
    nav["page"] = max(0, min(nav["page"], pages - 1))
    chunk = show[nav["page"] * PAGE_SIZE:(nav["page"] + 1) * PAGE_SIZE]
    sel = nav["sel"]
    opts = []
    if path != "/":
        opts.append(O("__up__", L("⬆️ یک پوشه بالاتر", "⬆️ Up one folder"), kind="nav"))
    if mode in ("folder", "folders"):
        if mode == "folders":
            on = path in sel
            opts.append(O("__select__", (L("➖ حذف این پوشه از لیست", "➖ Remove this folder from the list") if on
                                         else L("➕ افزودن این پوشه به لیست", "➕ Add this folder to the list")),
                          path, kind="primary"))
        else:
            opts.append(O("__select__", L("✅ همین پوشه را انتخاب کن", "✅ Choose this folder"), path, kind="primary"))
    for e in chunk:
        name = e["name"]
        isdir = bool(e.get("isdir"))
        hint = "" if isdir else fmt_size(e.get("size", 0))
        if mode == "folders":
            full = jn(path, name)
            opts.append(O("d:" + name, "📁 " + name, kind="dir", selected=(full in sel)))
        elif folders_only:
            opts.append(O("d:" + name, "📁 " + name, kind="dir"))
        elif mode == "items":
            if isdir:
                opts.append(O("d:" + name, "📁 " + name, kind="dir", alt={"value": "t:" + name, "label": ("☑" if name in sel else "☐")},
                              selected=(name in sel)))
            else:
                opts.append(O("t:" + name, "📄 " + name, hint, kind="file", selected=(name in sel)))
        else:  # item / hub
            if isdir:
                opts.append(O("d:" + name, "📁 " + name, kind="dir", alt={"value": "s:" + name, "label": L("انتخاب", "Select")}))
            else:
                opts.append(O("s:" + name, "📄 " + name, hint, kind="file"))
    if nav["page"] > 0:
        opts.append(O("__prev__", L("◀️ صفحه‌ی قبل", "◀️ Previous page"), kind="nav"))
    if nav["page"] < pages - 1:
        opts.append(O("__more__", L("▶️ صفحه‌ی بعد (%d از %d)", "▶️ Next page (%d of %d)") % (nav["page"] + 2, pages), kind="nav"))
    if mode in ("items", "folders"):
        n = len(sel)
        opts.append(O("__done__", (L("✔️ تمام (%d انتخاب شده)", "✔️ Done (%d selected)") % n), kind="primary"))
    if mode == "hub":
        if c.perms.get("allow_mkdir") and not (path == "/" and is_virtual_root(storage_root())):
            opts.append(O("__cmd__:mkdir", L("📂 ساخت پوشه‌ی جدید اینجا", "📂 New folder here"), kind="cmd"))
        if c.perms.get("allow_upload") and not (path == "/" and is_virtual_root(storage_root())):
            opts.append(O("__cmd__:upload", L("⬆️ آپلود فایل اینجا", "⬆️ Upload here"), kind="cmd"))
        if c.perms.get("allow_search"):
            opts.append(O("__cmd__:search", L("🔎 جستجو", "🔎 Search"), kind="cmd"))
    head = L("📂 مسیر: ", "📂 Folder: ") + path
    if not show:
        head += "\n" + (L("(این پوشه خالی است", "(This folder is empty")
                         if ents == [] and info.get("sdinfo") != "No USB mounted" else L("(موردی برای نمایش نیست", "(Nothing to show"))
        if not c.perms.get("allow_download") and not c.perms.get("allow_show_files_when_download_disabled"):
            head += L(" — نمایش فایل‌ها برای شما غیرفعال است", " — file listing is disabled for you")
        head += ")"
    if mode == "folders":
        head += "\n" + (L("پوشه‌های انتخاب‌شده: ", "Selected folders: ") + (", ".join(sel) if sel else L("هیچ", "none")))
    if mode == "items":
        head += "\n" + L("با ☐/تیک موارد را انتخاب کن و در پایان «تمام» را بزن.", "Tick items, then press Done.")
    return head, opts


def browse_submit(c, step, value):
    """Returns (done, result). Raises AErr for invalid choices."""
    mode = _bmode(c, step)
    nav = _nav(c, step)
    path = nav["path"]
    v = str(value)
    if v == "__up__":
        nav["path"], nav["page"] = parent_of(path), 0
        return False, None
    if v == "__more__":
        nav["page"] += 1
        return False, None
    if v == "__prev__":
        nav["page"] -= 1
        return False, None
    ents, _ = _ls(path)
    by_name = {e["name"]: e for e in ents}

    if v.startswith("d:"):
        e = by_name.get(v[2:])
        if not e or not e.get("isdir"):
            raise AErr(L("این پوشه دیگر وجود ندارد.", "That folder no longer exists."))
        nav["path"], nav["page"] = jn(path, e["name"]), 0
        return False, None

    if v == "__select__" and mode == "folder":
        if step.get("write") and path == "/" and is_virtual_root(storage_root()):
            raise AErr(L("اول یکی از پوشه‌های اختصاصی‌ات را باز کن (اینجا فقط میانبر پوشه‌هاست).",
                         "Open one of your assigned folders first."))
        return True, path
    if v == "__select__" and mode == "folders":
        if path in nav["sel"]:
            nav["sel"].remove(path)
        else:
            if path == "/":
                raise AErr(L("ریشه‌ی فلش را نمی‌شود اضافه کرد؛ یک پوشه‌ی مشخص انتخاب کن.",
                             "You cannot add the drive root; pick a specific folder."))
            nav["sel"].append(path)
        return False, None
    if v == "__done__" and mode == "folders":
        return True, list(nav["sel"])
    if v == "__done__" and mode == "items":
        if not nav["sel"]:
            raise AErr(L("هنوز چیزی انتخاب نکرده‌ای.", "Nothing selected yet."))
        items = []
        for n in nav["sel"]:
            e = by_name.get(n)
            if e:
                items.append({"path": jn(path, n), "name": n, "isdir": bool(e.get("isdir")), "parent": path})
        if not items:
            raise AErr(L("موارد انتخاب‌شده دیگر وجود ندارند.", "The selected items no longer exist."))
        return True, items
    if v.startswith("t:") and mode == "items":
        n = v[2:]
        if n not in by_name:
            raise AErr(L("این مورد دیگر وجود ندارد.", "That item no longer exists."))
        if n in nav["sel"]:
            nav["sel"].remove(n)
        else:
            nav["sel"].append(n)
        return False, None
    if v.startswith("s:") and mode in ("item", "hub"):
        e = by_name.get(v[2:])
        if not e:
            raise AErr(L("این مورد دیگر وجود ندارد.", "That item no longer exists."))
        item = {"path": jn(path, e["name"]), "name": e["name"], "isdir": bool(e.get("isdir")), "parent": path}
        return True, ([item] if step.get("as_list") or step.get("mode") == "pick" else item)
    if v.startswith("__cmd__:") and mode == "hub":
        return True, {"cmd": v.split(":", 1)[1], "path": path}
    raise AErr(L("این گزینه معتبر نیست.", "Invalid choice."))


# ============================================================================
# STEP RENDER / SUBMIT
# ============================================================================
def _opts(c, step):
    key = "opts:" + step["name"]
    if key not in c.st["cache"]:
        c.st["cache"][key] = step["options"](c)
    return c.st["cache"][key]


def _clear_opts(c, step=None):
    for k in [k for k in c.st["cache"] if k.startswith("opts:")]:
        c.st["cache"].pop(k, None)


def render_step(c, error=None, prefix=None):
    st = c.st
    sk = SKILLS[st["skill"]]
    step = sk["steps"][st["step"]]
    msgs = []
    if prefix:
        msgs.extend(prefix)
    if error:
        msgs.append(M("⚠️ " + error, "error"))
    kind = step["kind"]
    prompt = tx(step["prompt"], c)
    inp = {"name": step["name"], "kind": kind, "optional": bool(step.get("optional")),
           "can_back": bool(st["trail"]), "secret": kind == "password"}
    try:
        if kind == "browse":
            head, opts = browse_render(c, step)
            prompt = prompt + "\n" + head
            inp["kind"] = "choice"
            inp["browse"] = True
            inp["options"] = opts
            inp["multiple"] = False
        elif kind == "choice":
            inp["options"] = _opts(c, step)
            if not inp["options"]:
                raise AErr(step.get("empty") and tx(step["empty"], c) or L("گزینه‌ای برای انتخاب نیست.", "No options available."))
        elif kind == "multi":
            inp["options"] = _opts(c, step)
            inp["multiple"] = True
            inp["min"] = step.get("min", 0)
        elif kind == "yesno":
            inp["options"] = [O("yes", L("✅ بله", "✅ Yes")), O("no", L("❌ خیر", "❌ No"))]
        elif kind in ("text", "password", "date", "confirmtext"):
            d = step.get("default")
            if callable(d):
                d = d(c)
            inp["default"] = "" if (d is None or kind == "password") else str(d)
            inp["placeholder"] = tx(step.get("placeholder", ""), c)
    except AErr as e:
        # step cannot be shown (e.g. nothing to choose from) -> end the flow gracefully
        _reset_flow(st)
        msgs.append(M(prompt, "info"))
        msgs.append(M("⚠️ " + str(e), "error"))
        return out(st, msgs, menu_input(c))
    msgs.append(M(prompt, "prompt"))
    return out(st, msgs, inp)


def _store(step, c, v):
    return step["store"](v, c) if step.get("store") else v


def submit_step(c, value):
    st = c.st
    sk = SKILLS[st["skill"]]
    step = sk["steps"][st["step"]]
    kind = step["kind"]
    name = step["name"]

    if value == "__skip__" and step.get("optional"):
        d = step.get("default")
        c.d[name] = d(c) if callable(d) else d
        st["trail"].append(name)
        return advance(c)

    if kind == "browse":
        done, res = browse_submit(c, step, value)
        if not done:
            return render_step(c)
        if step.get("validate"):
            res = step["validate"](res, c)
        c.d[name] = res
        st["nav"].pop(name, None)
    elif kind == "choice":
        v = str(value)
        for o in _opts(c, step):
            if o["value"] == v and not o.get("disabled"):
                c.d[name] = _store(step, c, v)
                break
        else:
            raise AErr(L("این گزینه معتبر نیست.", "Invalid choice."))
        if step.get("validate"):
            c.d[name] = step["validate"](c.d[name], c)
    elif kind == "multi":
        vals = value if isinstance(value, list) else [value]
        vals = [str(x) for x in vals][:100]
        valid = {o["value"] for o in _opts(c, step) if not o.get("disabled")}
        if any(v not in valid for v in vals):
            raise AErr(L("یکی از گزینه‌ها معتبر نیست.", "One of the options is invalid."))
        if len(vals) < step.get("min", 0):
            raise AErr(L("حداقل %d مورد را انتخاب کن.", "Choose at least %d.") % step.get("min", 0))
        c.d[name] = _store(step, c, list(dict.fromkeys(vals)))
    elif kind == "yesno":
        v = norm(value)
        if v in YES_WORDS or v == "yes":
            c.d[name] = True
        elif v in NO_WORDS or v == "no":
            c.d[name] = False
        else:
            raise AErr(L("با «بله» یا «خیر» جواب بده.", "Please answer yes or no."))
    else:  # text / password / date / confirmtext
        raw = str(value if value is not None else "")
        if kind != "password":
            raw = raw.strip()
        raw = raw[:step.get("max", 500 if kind != "password" else 128)]
        if kind == "date":
            if raw == "" and step.get("optional"):
                v = ""
            else:
                v = parse_date(raw)
        elif kind == "confirmtext":
            if norm(raw) != norm(step["expected"]):
                raise AErr(L("عبارت تایید درست نیست؛ کار انجام نشد.", "The confirmation word does not match."))
            v = True
        else:
            if raw == "":
                if step.get("optional"):
                    d = step.get("default")
                    v = d(c) if callable(d) else d
                else:
                    raise AErr(L("این مورد لازم است.", "This field is required."))
            else:
                v = step["validate"](raw, c) if step.get("validate") else raw
        c.d[name] = v
    st["trail"].append(name)
    return advance(c)


def advance(c):
    st = c.st
    sk = SKILLS[st["skill"]]
    for i, stp in enumerate(sk["steps"]):
        if stp["name"] in c.d:
            continue
        if stp.get("skip") and stp["skip"](c):
            continue
        st["step"] = i
        _clear_opts(c)
        return render_step(c)
    return finish(c)


def start_skill(c, sid, prefill=None, prefix=None):
    sk = SKILLS[sid]
    reason = sk["need"](c)
    if reason:
        return out(c.st, (prefix or []) + [M("🚫 %s\n%s" % (tx(sk["title"]), reason), "error")], menu_input(c))
    _reset_flow(c.st)
    c.d = c.st["data"]
    c.st["skill"] = sid
    for k, v in (prefill or {}).items():
        step = next((s for s in sk["steps"] if s["name"] == k), None)
        if step and step.get("validate") and step["kind"] in ("text",):
            try:
                v = step["validate"](v, c)
            except AErr:
                continue
        c.d[k] = v
    intro = [M("%s %s" % (sk["icon"], tx(sk["title"])), "title")]
    try:
        return _prepend(advance(c), (prefix or []) + intro)
    except AErr as e:
        _reset_flow(c.st)
        return out(c.st, (prefix or []) + intro + [M("⚠️ " + str(e), "error")], menu_input(c))


def _prepend(res, msgs):
    res["messages"] = list(msgs) + res["messages"]
    return res


def go_back(c):
    st = c.st
    if not st["skill"]:
        return show_menu(c)
    st["pending"] = None
    if not st["trail"]:
        _reset_flow(st)
        return show_menu(c, [M(L("به منوی اصلی برگشتیم.", "Back to the main menu."))])
    name = st["trail"].pop()
    c.d.pop(name, None)
    st["nav"].pop(name, None)
    return advance(c)


# ============================================================================
# FINISH / CONFIRM / EXECUTE
# ============================================================================
def finish(c):
    st = c.st
    sk = SKILLS[st["skill"]]
    risk = sk["risk"](c) if callable(sk["risk"]) else sk["risk"]
    if risk == "none":
        return execute(c)
    token = secrets.token_urlsafe(12)
    st["pending"] = {"token": token, "skill": sk["id"], "exp": time.time() + CONFIRM_TTL, "risk": risk}
    return _confirm_out(c, token, risk)


def _confirm_out(c, token, risk):
    st = c.st
    sk = SKILLS[st["skill"]]
    summ = sk["summary"](c) if sk["summary"] else tx(sk["title"])
    if isinstance(summ, (list, tuple)):
        summ = "\n".join(str(x) for x in summ)
    head = L("📝 خلاصه‌ی کاری که می‌خواهم انجام بدهم:", "📝 Here is what I am about to do:")
    msgs = [M(head + "\n" + summ, "summary")]
    if risk == "high":
        msgs.append(M(L("⚠️ این کار حساس/غیرقابل‌بازگشت است. مطمئنی؟", "⚠️ This is sensitive / hard to undo. Are you sure?"), "warn"))
    else:
        msgs.append(M(L("انجام بدهم؟", "Shall I go ahead?"), "prompt"))
    return out(st, msgs, {"kind": "confirm", "token": token, "risk": risk, "can_back": bool(st["trail"])})


def refresh_view(c):
    """Re-render the current state in the current language (used when the UI language changes)."""
    st = c.st
    _clear_opts(c)                      # option labels were cached in the previous language
    st["cache"].pop("sr", None); st["cache"].pop("srq", None)
    p = st.get("pending")
    if st["skill"] and p and time.time() <= p["exp"]:
        res = _confirm_out(c, p["token"], p["risk"])
    elif st["skill"] and st["step"] is not None:
        res = render_step(c)
    else:
        res = out(st, [], menu_input(c))
    res["catalog"] = menu_input(c)
    return res


def handle_confirm(c, token, yes):
    st = c.st
    p = st.get("pending")
    if not p or p["token"] != token or time.time() > p["exp"] or p["skill"] != st.get("skill"):
        st["pending"] = None
        return show_menu(c, [M(L("این درخواست تایید منقضی یا نامعتبر است. دوباره شروع کن.",
                                 "That confirmation expired or is invalid. Please start again."), "error")])
    st["pending"] = None
    if not yes:
        title = tx(SKILLS[st["skill"]]["title"])
        _reset_flow(st)
        return show_menu(c, [M(L("باشه، «%s» انجام نشد.", "OK, “%s” was not done.") % title, "info")])
    return execute(c)


def execute(c):
    st = c.st
    sk = SKILLS[st["skill"]]
    msgs, actions, chain = [], [], None
    try:
        reason = sk["need"](c)          # re-check permissions at execution time
        if reason:
            raise AErr(reason)
        res = sk["run"](c)
        if isinstance(res, str):
            res = {"text": res}
        res = res or {}
        if res.get("text"):
            msgs.append(M(res["text"], res.get("kind", "success")))
        actions = res.get("actions", [])
        chain = res.get("chain")
        if sk["risk"] != "none":
            try:
                N("log_activity")("Assistant: " + sk["id"], short(res.get("log", ""), 120), username=c.ident["name"])
            except Exception:
                pass
    except AErr as e:
        msgs.append(M("❌ " + str(e), "error"))
    except Exception as e:  # never crash the chat
        print("[ASSISTANT] unexpected error in", sk["id"], repr(e))
        msgs.append(M(L("❌ خطای غیرمنتظره رخ داد. دوباره تلاش کن.", "❌ Unexpected error. Please try again."), "error"))
    _reset_flow(st)
    c.d = st["data"]
    if chain:
        return start_skill(c, chain[0], chain[1] if len(chain) > 1 else None, prefix=msgs)
    return out(st, msgs, menu_input(c, compact=True), actions)


# ============================================================================
# MENU
# ============================================================================
def menu_input(c, compact=False):
    groups = []
    for gid, icon, title in GROUPS:
        items = []
        for sid in ORDER:
            sk = SKILLS[sid]
            if sk["group"] != gid:
                continue
            # skills that make no sense for this role are hidden; others are shown disabled with the reason
            if sk["role"] and (sk["role"] == "admin") != c.is_admin:
                continue
            reason = sk["need"](c)
            items.append({"id": sid, "icon": sk["icon"], "title": tx(sk["title"]), "desc": tx(sk["desc"]),
                          "enabled": reason is None, "reason": reason or ""})
        if items:
            groups.append({"id": gid, "icon": icon, "title": L(*title), "items": items})
    return {"kind": "menu", "groups": groups, "compact": compact}


def show_menu(c, prefix=None, greet=False):
    _reset_flow(c.st)
    c.d = c.st["data"]
    msgs = list(prefix or [])
    if greet:
        who = c.ident["name"] or ""
        if c.is_admin:
            msgs.append(M(L("سلام %s 👋\nمن دستیار شخصی‌ات هستم. هر کاری لازم داری (ساخت عضو جدید، مدیریت فایل‌ها، پروژه‌ها، شبکه، تنظیمات ...) "
                            "از منو انتخاب کن یا بنویس؛ اطلاعات لازم را خودم می‌پرسم و قبل از هر تغییر از تو تایید می‌گیرم.",
                            "Hi %s 👋\nI'm your personal assistant. Pick a task from the menu or just type it (create a member, manage files, "
                            "projects, network, settings…). I'll ask for what I need and confirm before changing anything.") % who, "info"))
        else:
            msgs.append(M(L("سلام %s 👋\nمن دستیار شخصی‌ات هستم و کارها را در محدوده‌ی دسترسی‌های خودت برایت انجام می‌دهم. از منو انتخاب کن یا بنویس چه کاری می‌خواهی.",
                            "Hi %s 👋\nI'm your personal assistant. I'll do things for you within your own permissions. Pick from the menu or type what you need.") % who, "info"))
    elif not msgs:
        msgs.append(M(L("چه کاری انجام بدهم؟", "What would you like to do?"), "info"))
    return out(c.st, msgs, menu_input(c))


# ============================================================================
# MESSAGE DISPATCHER
# ============================================================================
def _match_option_text(c, text):
    """When a choice step is waiting and the user typed text: match label."""
    st = c.st
    step = SKILLS[st["skill"]]["steps"][st["step"]]
    if step["kind"] not in ("choice", "yesno", "multi"):
        return None
    if step["kind"] == "yesno":
        return text
    t = norm(text)
    opts = [o for o in _opts(c, step) if not o.get("disabled")]
    exact = [o for o in opts if norm(o["label"]) == t or norm(o["value"]) == t]
    if len(exact) == 1:
        return exact[0]["value"]
    part = [o for o in opts if t and t in norm(o["label"])]
    if len(part) == 1:
        return part[0]["value"]
    return None


def idle_text(c, text):
    t = norm(text)
    if t in MENU_WORDS:
        return show_menu(c, greet=True)
    sid, verb = match_intent(text)
    if sid:
        sk = SKILLS[sid]
        prefill = {}
        if sk["extract"]:
            try:
                prefill = sk["extract"](text) or {}
            except Exception:
                prefill = {}
        return start_skill(c, sid, prefill)
    if verb:
        cands = []
        for sid2 in VERB_HINTS.get(verb, []):
            if sid2 in SKILLS and SKILLS[sid2]["need"](c) is None:
                cands.append(sid2)
        if cands:
            items = [{"id": s, "icon": SKILLS[s]["icon"], "title": tx(SKILLS[s]["title"]), "desc": tx(SKILLS[s]["desc"]),
                      "enabled": True, "reason": ""} for s in cands]
            return out(c.st, [M(L("منظورت کدام یک از این‌هاست؟", "Which of these do you mean?"), "prompt")],
                       {"kind": "menu", "groups": [{"id": "x", "icon": "💡", "title": L("پیشنهادها", "Suggestions"), "items": items}],
                        "compact": True})
    return show_menu(c, [M(L("متوجه نشدم 🤔 یکی از گزینه‌های زیر را انتخاب کن یا با کلمات دیگری بنویس (مثلا «عضو جدید بساز»، «فایل‌ها را نشان بده»، «شبکه»).",
                             "I didn't get that 🤔 Pick one below or rephrase (e.g. “create a new member”, “show my files”, “network”)."), "info")])


def process(req, ident):
    st = get_state(req.get("cid"), ident)
    st["lang"] = "fa" if req.get("lang") == "fa" else "en"
    _tl.lang = st["lang"]
    c = Ctx(st, ident)
    typ = str(req.get("type") or "")
    value = req.get("value")

    try:
        if typ == "start":
            return show_menu(c, greet=True)
        if typ == "menu":
            return show_menu(c)
        if typ == "refresh":
            return refresh_view(c)
        if typ == "cancel":
            was = bool(st["skill"])
            return show_menu(c, [M(L("لغو شد. هیچ تغییری اعمال نشد.", "Cancelled. Nothing was changed."), "info")] if was else None)
        if typ == "back":
            return go_back(c)
        if typ == "skill":
            sid = str(value or "")
            if sid not in SKILLS:
                return show_menu(c)
            return start_skill(c, sid)
        if typ == "confirm":
            return handle_confirm(c, str(req.get("token") or ""), bool(value) and str(value) in ("yes", "true", "1"))

        if typ == "text":
            text = str(value or "")[:500]
            t = norm(text)
            if t in CANCEL_WORDS:
                return process({**req, "type": "cancel"}, ident)
            if st["skill"] and st.get("pending"):
                # waiting for confirmation: allow typing yes/no
                if t in YES_WORDS:
                    return handle_confirm(c, st["pending"]["token"], True)
                if t in NO_WORDS:
                    return handle_confirm(c, st["pending"]["token"], False)
                return out(st, [M(L("برای ادامه «تایید» یا «لغو» را بزن (یا بنویس بله/خیر).",
                                    "Press Confirm or Cancel (or type yes/no)."), "info")],
                           {"kind": "confirm", "token": st["pending"]["token"], "risk": st["pending"]["risk"],
                            "can_back": bool(st["trail"])})
            if st["skill"] and st["step"] is not None:
                if t in BACK_WORDS:
                    return go_back(c)
                step = SKILLS[st["skill"]]["steps"][st["step"]]
                if step["kind"] in ("choice", "multi", "yesno") or step["kind"] == "browse":
                    m = None if step["kind"] == "browse" else _match_option_text(c, text)
                    if m is None:
                        # not an option -> maybe the user is asking for a different task
                        sid, _v = match_intent(text)
                        if sid and sid != st["skill"]:
                            return idle_text(c, text)
                        if step["kind"] == "browse":
                            return render_step(c, error=L("از گزینه‌های لیست انتخاب کن.", "Please pick from the list."))
                        return render_step(c, error=L("از گزینه‌های زیر یکی را انتخاب کن.", "Please pick one of the options below."))
                    if step["kind"] == "multi":
                        m = [m]
                    return _guarded_submit(c, m)
                return _guarded_submit(c, text)
            return idle_text(c, text)

        if typ == "choice":
            if not st["skill"] or st["step"] is None:
                return show_menu(c)
            if isinstance(value, list):
                value = [str(x)[:300] for x in value[:100]]
            else:
                value = str(value if value is not None else "")[:300]
            return _guarded_submit(c, value)
    except AErr as e:
        return out(st, [M("⚠️ " + str(e), "error")], menu_input(c))
    return show_menu(c)


def _guarded_submit(c, value):
    try:
        return submit_step(c, value)
    except AErr as e:
        if c.st["skill"] and c.st["step"] is not None:
            return render_step(c, error=str(e))
        return out(c.st, [M("⚠️ " + str(e), "error")], menu_input(c))


# ============================================================================
# SKILLS: FILES
# ============================================================================
def _item_actions_options(c):
    t = c.d.get("target") or {}
    opts = []
    if t.get("isdir"):
        opts.append(O("open", L("📂 باز کردن پوشه", "📂 Open folder")))
    if c.perms.get("allow_download"):
        opts.append(O("download", L("⬇️ دانلود (پوشه به‌صورت zip)", "⬇️ Download (folders as zip)") if t.get("isdir")
                      else L("⬇️ دانلود", "⬇️ Download")))
    if c.perms.get("allow_rename"):
        opts.append(O("rename", L("✏️ تغییر نام", "✏️ Rename")))
    if c.perms.get("allow_delete"):
        opts.append(O("delete", L("🗑 حذف", "🗑 Delete")))
    return opts


def _chain_for_item(c, action, target):
    item = dict(target)
    if action == "open":
        return {"chain": ("files.browse", {"_start": item["path"]})}
    if action == "download":
        return {"chain": ("files.download", {"targets": [item]})}
    if action == "rename":
        return {"chain": ("files.rename", {"target": item})}
    if action == "delete":
        return {"chain": ("files.delete", {"targets": [item]})}
    return {"text": L("کاری انتخاب نشد.", "No action chosen."), "kind": "info"}


@skill("files.browse", "files", ("مرور فایل‌ها", "Browse files"),
       ("پوشه‌ها را باز کن و روی هر فایل/پوشه کار انجام بده", "Open folders and act on any file/folder"),
       icon="🗂", need=req_storage,
       kw=[(N_FILE, V_LIST), (N_FOLDER, V_LIST), (_rx(["فایل ها", "فایلها", "files", "my files", "browse", "مرور"]),)],
       steps=[
           S("target", "browse", ("کجا بروم؟ پوشه را باز کن یا روی یک مورد «انتخاب» بزن.", "Where to? Open a folder or select an item."),
             mode="hub", start=lambda c: c.d.get("_start") or "/"),
           S("action", "choice", ("با این مورد چه کار کنم؟", "What do you want to do with it?"),
             options=_item_actions_options, skip=lambda c: "cmd" in (c.d.get("target") or {})),
       ])
def _run_browse(c):
    t = c.d["target"]
    if "cmd" in t:
        if t["cmd"] == "mkdir":
            return {"chain": ("files.mkdir", {"folder": t["path"]})}
        if t["cmd"] == "upload":
            return {"chain": ("files.upload", {"folder": t["path"]})}
        if t["cmd"] == "search":
            return {"chain": ("files.search", {})}
    return _chain_for_item(c, c.d["action"], t)


def _search_term(text):
    n = extract_name(text)
    if n:
        return n
    t = re.sub(r"(جستجو|جست و جو|سرچ|پیدا|دنبال|search|find|look for|for|فایل|فایل ها|file|files|کن|کنم|را|رو|برای|بین|my|the|me|please|لطفا)", " ", norm(text))
    t = re.sub(r"\s+", " ", t).strip()
    return t[:100] or None


@skill("files.search", "files", ("جستجوی فایل", "Search files"),
       ("اسم فایل یا پوشه را بنویس تا پیدا کنم", "Type a file/folder name and I'll find it"),
       icon="🔎", need=allof(req_storage, req_perm("allow_search")),
       kw=[(V_SEARCH,), (N_FILE, V_SEARCH)],
       extract=lambda t: {"q": _search_term(t)} if _search_term(t) else {},
       steps=[
           S("q", "text", ("چه چیزی را جستجو کنم؟ (بخشی از نام کافی است)", "What should I look for? (part of the name is enough)"),
             validate=lambda v, c: _nonempty(v, c)[:100]),
           S("target", "choice", lambda c: _search_prompt(c), options=lambda c: _search_options(c),
             store=lambda v, c: c.st["cache"]["sr"][int(v[2:])],
             empty=("چیزی پیدا نشد. اسم دیگری را امتحان کن.", "Nothing found. Try another word.")),
           S("action", "choice", ("با این مورد چه کار کنم؟", "What do you want to do with it?"), options=_item_actions_options),
       ])
def _run_search(c):
    return _chain_for_item(c, c.d["action"], c.d["target"])


def _search_prompt(c):
    _search_options(c)
    n = len(c.st["cache"].get("sr", []))
    extra = L(" (نمایش ۵۰ مورد اول؛ جستجو را دقیق‌تر کن)", " (first 50 shown; refine your search)") if c.st["cache"].get("srt") else ""
    return L("%d مورد برای «%s» پیدا شد%s. یکی را انتخاب کن:", "%d result(s) for “%s”%s. Pick one:") % (n, c.d.get("q", ""), extra)


def _search_options(c):
    cache = c.st["cache"]
    if cache.get("srq") != c.d.get("q"):
        data = api_ok("GET", "/api/search", params={"q": c.d.get("q", ""), "dir": "/"})
        res = []
        for e in data.get("entries", [])[:50]:
            p = str(e.get("path", ""))
            res.append({"path": p, "name": e.get("name", base_of(p)), "isdir": bool(e.get("isdir")),
                        "parent": parent_of(p), "size": e.get("size", 0)})
        cache["sr"], cache["srq"], cache["srt"] = res, c.d.get("q"), bool(data.get("truncated")) or len(data.get("entries", [])) > 50
    return [O("r:%d" % i, ("📁 " if r["isdir"] else "📄 ") + r["name"],
              r["parent"] if r["isdir"] else "%s · %s" % (r["parent"], fmt_size(r["size"])))
            for i, r in enumerate(cache["sr"])]


@skill("files.upload", "files", ("آپلود فایل", "Upload files"),
       ("پوشه‌ی مقصد را انتخاب کن، بعد فایل‌ها را از دستگاهت بفرست", "Pick the destination, then send files from your device"),
       icon="⬆️", need=allof(req_storage, req_perm("allow_upload")), risk="low",
       kw=[(V_UP,), (N_FILE, V_UP)],
       steps=[S("folder", "browse", ("فایل‌ها در کدام پوشه آپلود شوند؟", "Which folder should the files go to?"),
                mode="folder", write=True)],
       summary=lambda c: [L("📁 مقصد: ", "📁 Destination: ") + c.d["folder"],
                          L("بعد از تایید، پنجره‌ی انتخاب فایل باز می‌شود. فایل‌های هم‌نام روی هم نوشته نمی‌شوند.",
                            "After you confirm, a file picker opens. Existing files are never overwritten.")])
def _run_upload(c):
    return {"text": L("📤 پنجره‌ی انتخاب فایل باز می‌شود (اگر باز نشد، دکمه‌ی «انتخاب فایل‌ها» را بزن).",
                      "📤 The file picker is opening (use the “Choose files” button if it doesn't)."),
            "kind": "info", "log": c.d["folder"],
            "actions": [{"type": "upload", "dir": c.d["folder"], "chunk": min(int(N("CHUNK_SIZE")), 8 * 1024 * 1024)}]}


@skill("files.download", "files", ("دانلود فایل", "Download files"),
       ("یک یا چند فایل/پوشه را انتخاب کن تا دانلود شود (چندتا = zip)", "Pick one or more items to download (several = zip)"),
       icon="⬇️", need=allof(req_storage, req_perm("allow_download")),
       kw=[(V_DOWN,), (N_FILE, V_DOWN)],
       steps=[S("targets", "browse", ("کدام موارد را دانلود کنم؟", "What should I download?"), mode="pick")])
def _run_download(c):
    items = c.d["targets"]
    if len(items) == 1 and not items[0]["isdir"]:
        it = items[0]
        return {"text": L("⬇️ دانلود «%s» شروع می‌شود.", "⬇️ Downloading “%s”.") % it["name"],
                "actions": [{"type": "download", "url": "/download?file=" + _q(it["path"]), "name": it["name"]}]}
    parents = {i["parent"] for i in items}
    if len(parents) != 1:
        raise AErr(L("همه‌ی موارد باید از یک پوشه باشند.", "All items must come from the same folder."))
    return {"text": L("📦 فایل zip آماده می‌شود و دانلود می‌شود (%d مورد).", "📦 Building a zip (%d item(s))…") % len(items),
            "actions": [{"type": "download_zip", "path": parents.pop(), "items": [i["name"] for i in items]}]}


def _q(s):
    from urllib.parse import quote
    return quote(s, safe="/")


@skill("files.mkdir", "files", ("ساخت پوشه", "Create folder"),
       ("یک پوشه‌ی جدید بساز", "Create a new folder"),
       icon="📂", need=allof(req_storage, req_perm("allow_mkdir")), risk="low",
       kw=[(N_FOLDER, V_NEW), (N_FOLDER, _rx(["بساز", "make", "create", "new"]))],
       extract=lambda t: {"name": extract_name(t)} if extract_name(t) else {},
       steps=[
           S("folder", "browse", ("پوشه در کجا ساخته شود؟", "Where should the new folder be created?"), mode="folder", write=True),
           S("name", "text", ("اسم پوشه‌ی جدید چیست؟", "What should the new folder be called?"),
             validate=lambda v, c: _check_free_name(c.d.get("folder", "/"), valid_name(v))),
       ],
       summary=lambda c: [L("📂 پوشه‌ی «%s»", "📂 Folder “%s”") % c.d["name"], L("در مسیر: ", "In: ") + c.d["folder"]])
def _run_mkdir(c):
    path = jn(c.d["folder"], c.d["name"])
    api_ok("GET", "/mkdir", params={"dir": path})
    return {"text": L("✅ پوشه‌ی «%s» ساخته شد.", "✅ Folder “%s” created.") % path, "log": path}


def _check_free_name(folder, name, ignore=None):
    try:
        e = _entry_exists(folder, name)
    except AErr:
        e = None
    if e and name != ignore:
        raise AErr(L("«%s» از قبل در این پوشه وجود دارد. اسم دیگری بنویس.", "“%s” already exists here. Pick another name.") % name)
    return name


@skill("files.rename", "files", ("تغییر نام", "Rename"),
       ("نام یک فایل یا پوشه را عوض کن", "Rename a file or folder"),
       icon="✏️", need=allof(req_storage, req_perm("allow_rename")), risk="low",
       kw=[(V_REN,), (N_FILE, V_REN), (N_FOLDER, V_REN)],
       steps=[
           S("target", "browse", ("کدام فایل/پوشه را تغییر نام بدهم؟", "Which file/folder should be renamed?"), mode="item"),
           S("newname", "text", lambda c: (L("نام جدید برای «%s» چیست؟", "New name for “%s”?") % c.d["target"]["name"]),
             validate=lambda v, c: _check_free_name(c.d["target"]["parent"], valid_name(v), ignore=c.d["target"]["name"])),
       ],
       summary=lambda c: [L("✏️ «%s» ← «%s»", "✏️ “%s” → “%s”") % (c.d["target"]["name"], c.d["newname"]),
                          L("در مسیر: ", "In: ") + c.d["target"]["parent"]])
def _run_rename(c):
    t = c.d["target"]
    if t["name"] == c.d["newname"]:
        return {"text": L("نام همان است؛ تغییری لازم نبود.", "Same name; nothing to do."), "kind": "info"}
    api_ok("GET", "/rename", params={"file": t["path"], "newname": c.d["newname"], "dir": "/"})
    return {"text": L("✅ نام به «%s» تغییر کرد.", "✅ Renamed to “%s”.") % c.d["newname"], "log": "%s -> %s" % (t["path"], c.d["newname"])}


@skill("files.delete", "files", ("حذف فایل/پوشه", "Delete files/folders"),
       ("یک یا چند مورد را برای همیشه پاک کن (با تایید)", "Permanently delete items (with confirmation)"),
       icon="🗑", need=allof(req_storage, req_perm("allow_delete")), risk="high",
       kw=[(N_FILE, V_DEL), (N_FOLDER, V_DEL)],
       steps=[S("targets", "browse", ("کدام موارد حذف شوند؟", "What should be deleted?"), mode="pick")],
       summary=lambda c: ([L("🗑 این موارد برای همیشه پاک می‌شوند (قابل بازگشت نیست):", "🗑 These will be permanently deleted:")] +
                          [("📁 " if i["isdir"] else "📄 ") + i["path"] + (L("  (با تمام محتویاتش)", "  (with everything inside)") if i["isdir"] else "")
                           for i in c.d["targets"][:15]] +
                          ([L("… و %d مورد دیگر", "… and %d more") % (len(c.d["targets"]) - 15)] if len(c.d["targets"]) > 15 else [])))
def _run_delete(c):
    ok, bad = [], []
    for it in c.d["targets"]:
        try:
            api_ok("GET", "/delete", params={"file": it["path"], "dir": "/"})
            ok.append(it["path"])
        except AErr as e:
            bad.append("%s (%s)" % (it["path"], e))
    parts = []
    if ok:
        parts.append(L("✅ %d مورد حذف شد.", "✅ %d item(s) deleted.") % len(ok))
    if bad:
        parts.append(L("⚠️ انجام نشد:\n", "⚠️ Failed:\n") + "\n".join(bad[:8]))
    return {"text": "\n".join(parts), "kind": "success" if not bad else "error", "log": ", ".join(ok)[:120]}


@skill("files.status", "files", ("وضعیت فلش و فضای خالی", "USB status & free space"),
       ("متصل بودن فلش، حجم کل و فضای خالی", "Is the drive connected, total & free space"),
       icon="💾",
       kw=[(_rx(["فضا", "حجم", "ظرفیت", "فلش", "usb", "storage", "space", "disk", "capacity"]),)])
def _run_status(c):
    ms = api_ok("GET", "/api/mount_status")
    if not ms.get("mounted"):
        return {"text": L("💾 فلش/حافظه متصل نیست.", "💾 No USB storage is connected."), "kind": "info"}
    root = storage_root()
    lines = [L("💾 فلش متصل است.", "💾 USB storage is connected.")]
    if not root:
        lines.append(L("ولی پوشه‌های مجاز شما در دسترس نیستند.", "But your assigned folders are not available."))
    else:
        _, data = api("GET", "/api/list", params={"dir": "/"})
        if isinstance(data, dict) and data.get("sdinfo"):
            names = {"USB Name": L("نام فلش", "USB Name"), "Total Size": L("حجم کل", "Total Size"),
                     "Used": L("استفاده‌شده", "Used"), "Free": L("فضای خالی", "Free")}
            for ln in str(data["sdinfo"]).splitlines():
                k, _, v = ln.partition(":")
                lines.append("• %s: %s" % (names.get(k.strip(), k.strip()), v.strip()) if _ else "• " + ln)
        if is_virtual_root(root) or root != N("current_mount"):
            lines.append(L("(آمار بالا مربوط به کل فلش است؛ شما فقط به پوشه‌های اختصاصی‌ات دسترسی داری.)",
                           "(Stats are for the whole drive; you can only access your assigned folders.)"))
    return {"text": "\n".join(lines), "kind": "info"}


# ============================================================================
# SKILLS: ME (account + client tasks)
# ============================================================================
@skill("me.whoami", "me", ("من کی‌ام و چه دسترسی‌هایی دارم؟", "Who am I & what can I do?"),
       ("نقش، دسترسی‌ها و پوشه‌های مجاز حساب فعلی", "Role, permissions and allowed folders"),
       icon="🪪",
       kw=[(_rx(["دسترسی", "اجازه", "مجاز", "permission", "access", "allowed", "who am i", "what can i"]),)])
def _run_whoami(c):
    role = L("مدیر (ادمین)", "Admin") if c.is_admin else L("کاربر (کلاینت)", "Client")
    lines = [L("🪪 %s — %s", "🪪 %s — %s") % (c.ident["name"], role)]
    lines.append(L("دسترسی‌های فعلی:", "Current permissions:"))
    for k in PERM_LABELS:
        lines.append("%s %s" % ("✅" if c.perms.get(k) else "❌", plabel(k)))
    if not c.is_admin:
        cd = N("get_client_by_id")(c.ident["id"]) or {}
        folders = N("get_client_root_folders")(cd)
        lines.append(L("📁 پوشه‌های مجاز: ", "📁 Allowed folders: ") + (", ".join(folders) if folders else L("کل فلش", "whole drive")))
    return {"text": "\n".join(lines), "kind": "info"}


_STATUS_LBL = {"todo": ("انجام نشده", "To do"), "in_progress": ("در حال انجام", "In progress"), "done": ("انجام شد", "Done")}
_PRIO_LBL = {"low": ("کم", "Low"), "medium": ("متوسط", "Medium"), "high": ("زیاد", "High"), "urgent": ("فوری", "Urgent")}
_PSTAT_LBL = {"active": ("فعال", "Active"), "on_hold": ("متوقف", "On hold"), "archived": ("بایگانی", "Archived")}


def slbl(k):
    return L(*_STATUS_LBL.get(k, (k, k)))


def plbl(k):
    return L(*_PRIO_LBL.get(k, (k, k)))


def _my_tasks():
    data = api_ok("GET", "/api/my_tasks")
    return data.get("tasks", [])


@skill("me.tasks", "me", ("کارهای من", "My tasks"),
       ("تسک‌هایی که مدیر به تو سپرده", "Tasks the admin assigned to you"),
       icon="📋", need=req_client,
       kw=[(N_TASK,), (_rx(["کارهای من", "کارام", "my tasks"]),)])
def _run_my_tasks(c):
    tasks = _my_tasks()
    if not tasks:
        return {"text": L("📋 فعلا کاری به تو سپرده نشده.", "📋 No tasks are assigned to you."), "kind": "info"}
    by = {}
    for t in tasks:
        by.setdefault(t["project_name"], []).append(t)
    lines = []
    for pn, ts in by.items():
        lines.append("📊 " + pn)
        for t in sorted(ts, key=lambda x: (x["status"] == "done", x.get("due") or "9999")):
            ic = {"todo": "⬜", "in_progress": "🟨", "done": "✅"}.get(t["status"], "•")
            due = (" · ⏰ " + t["due"]) if t.get("due") else ""
            lines.append("  %s %s [%s]%s" % (ic, t["title"], plbl(t["priority"]), due))
    return {"text": "\n".join(lines), "kind": "info"}


def _my_task_options(c):
    return [O("%s|%s" % (t["project_id"], t["id"]), "%s  (%s)" % (t["title"], slbl(t["status"])), t["project_name"])
            for t in _my_tasks()]


@skill("me.task_update", "me", ("به‌روزرسانی تسک من", "Update my task"),
       ("وضعیت یک تسک را عوض کن یا برای مدیر یادداشت بگذار", "Change a task's status or leave a note"),
       icon="✅", need=req_client, risk="low",
       kw=[(N_TASK, _rx(["انجام", "تموم", "تمام", "شروع", "done", "finish", "complete", "start", "note", "یادداشت"])),
           (_rx(["تموم شد", "انجام شد", "i finished", "mark done"]),)],
       steps=[
           S("task", "choice", ("کدام تسک؟", "Which task?"), options=_my_task_options,
             empty=("کاری به تو سپرده نشده.", "No tasks assigned to you.")),
           S("what", "choice", ("چه کاری انجام بدهم؟", "What would you like to do?"),
             options=lambda c: [O("status", L("🔄 تغییر وضعیت", "🔄 Change status")), O("note", L("📝 گذاشتن یادداشت برای مدیر", "📝 Leave a note for the admin"))]),
           S("status", "choice", ("وضعیت جدید؟", "New status?"),
             options=lambda c: [O(k, slbl(k)) for k in ("todo", "in_progress", "done")], skip=lambda c: c.d.get("what") != "status"),
           S("note", "text", ("یادداشتت را بنویس (حداکثر ۵۰۰ نویسه؛ برای پاک کردن یادداشت، یک خط تیره - بفرست):",
                              "Write your note (max 500 chars; send - to clear it):"),
             max=500, skip=lambda c: c.d.get("what") != "note"),
       ],
       summary=lambda c: [L("📋 تسک: ", "📋 Task: ") + _task_title(c), ((L("🔄 وضعیت جدید: ", "🔄 New status: ") + slbl(c.d["status"])) if c.d.get("what") == "status"
                                                                          else L("📝 یادداشت: ", "📝 Note: ") + c.d.get("note", ""))])
def _run_my_task_update(c):
    pid, tid = c.d["task"].split("|", 1)
    body = {}
    if c.d["what"] == "status":
        body["status"] = c.d["status"]
    else:
        body["note"] = "" if c.d["note"] == "-" else c.d["note"]
    api_ok("POST", "/api/my_tasks/%s/%s" % (pid, tid), body=body)
    return {"text": L("✅ انجام شد.", "✅ Done."), "log": c.d["task"]}


def _task_title(c):
    for o in _my_task_options(c):
        if o["value"] == c.d.get("task"):
            return o["label"]
    return "?"


# ============================================================================
# SKILLS: CLIENTS (admin)
# ============================================================================
def _clients():
    return api_ok("GET", "/api/client_auth").get("clients", [])


def _client(cid):
    return api_ok("GET", "/api/client_auth/" + str(cid)).get("client", {})


def _client_options(c):
    out_ = []
    for cl in sorted(_clients(), key=lambda x: x["username"].lower()):
        n = sum(1 for v in cl.get("permissions", {}).values() if v)
        folders = cl.get("root_folders") or []
        hint = L("%d دسترسی فعال · ", "%d perms on · ") % n + (L("%d پوشه", "%d folder(s)") % len(folders) if folders else L("کل فلش", "whole drive"))
        out_.append(O(cl["id"], "👤 " + cl["username"], hint))
    return out_


def _client_name(cid):
    for cl in _clients():
        if cl["id"] == cid:
            return cl["username"]
    return "?"


def _v_username(exclude_id=None):
    def f(v, c):
        v = str(v).strip()
        if not v or len(v) > 64 or re.search(r"[\x00-\x1f]", v):
            raise AErr(L("نام کاربری باید ۱ تا ۶۴ نویسه و بدون کاراکتر کنترلی باشد.", "Username must be 1–64 characters."))
        for cl in _clients():
            if cl["username"].lower() == v.lower() and cl["id"] != exclude_id:
                raise AErr(L("این نام کاربری قبلا وجود دارد؛ یکی دیگر انتخاب کن.", "That username already exists."))
        return v
    return f


def _v_password(v, c):
    if len(v) < 6:
        raise AErr(L("رمز باید حداقل ۶ نویسه باشد.", "Password must be at least 6 characters."))
    return v


def _gen_password():
    alphabet = "abcdefghjkmnpqrstuvwxyzABCDEFGHJKMNPQRSTUVWXYZ23456789"
    return "".join(secrets.choice(alphabet) for _ in range(10))


def _preset_options(c):
    return [
        O("view", L("👀 فقط مشاهده، جستجو و دانلود", "👀 View, search & download only")),
        O("viewupload", L("⬆️ مشاهده + آپلود + ساخت پوشه", "⬆️ View + upload + create folders")),
        O("full", L("🔓 دسترسی کامل (حذف و تغییر نام هم)", "🔓 Full access (incl. delete & rename)")),
        O("inherit", L("⚙️ مطابق تنظیمات عمومی", "⚙️ Follow the global settings")),
        O("custom", L("🎛 سفارشی (تک‌تک انتخاب می‌کنم)", "🎛 Custom (pick one by one)")),
    ]


def _perm_multi_options(current=None):
    def f(c):
        cur = current(c) if callable(current) else (current or {})
        return [O(k, plabel(k), selected=bool(cur.get(k))) for k in PERM_LABELS]
    return f


def _perm_result(c, prefix=""):
    p = c.d.get(prefix + "preset")
    if p == "custom":
        chosen = set(c.d.get(prefix + "perms_custom") or [])
        return {k: (k in chosen) for k in PERM_LABELS}
    return dict(PERM_PRESETS[p])


def _perm_text(perms):
    if not perms:
        return L("مطابق تنظیمات عمومی", "follows the global settings")
    on = [plabel(k) for k, v in perms.items() if v]
    return ", ".join(on) if on else L("هیچ (فقط ورود)", "none")


def _pw_steps():
    return [
        S("pwmode", "choice", ("رمز عبور را چطور تعیین کنیم؟", "How should the password be set?"),
          options=lambda c: [O("auto", L("🎲 خودت یک رمز قوی بساز", "🎲 Generate a strong one for me")),
                             O("manual", L("⌨️ خودم می‌نویسم", "⌨️ I'll type it"))]),
        S("password", "password", ("رمز عبور را بنویس (حداقل ۶ نویسه):", "Type the password (min 6 chars):"),
          validate=_v_password, skip=lambda c: c.d.get("pwmode") != "manual"),
    ]


def _final_password(c):
    if c.d.get("pwmode") == "auto":
        pw = c.st["cache"].get("genpw")
        if not pw:
            pw = c.st["cache"]["genpw"] = _gen_password()
        return pw
    return c.d.get("password")


@skill("clients.list", "clients", ("لیست اعضا", "List members"),
       ("همه‌ی کلاینت‌ها با دسترسی و پوشه‌هایشان", "All clients with their permissions and folders"),
       icon="📋", need=req_admin,
       kw=[(N_CLIENT, V_LIST), (_rx(["اعضا", "کاربران", "کلاینت ها", "clients", "members", "users"]),)])
def _run_clients_list(c):
    cl = _clients()
    if not cl:
        return {"text": L("هنوز هیچ عضوی نساخته‌ای. «ساخت عضو جدید» را بزن.", "No members yet."), "kind": "info"}
    lines = [L("👥 %d عضو:", "👥 %d member(s):") % len(cl)]
    for x in sorted(cl, key=lambda k: k["username"].lower()):
        f = x.get("root_folders") or []
        lines.append("• %s — %s | %s" % (x["username"], _perm_text(x.get("permissions") or {}) if x.get("permissions") else L("دسترسی عمومی", "global perms"),
                                          (L("پوشه‌ها: ", "folders: ") + ", ".join(f)) if f else L("کل فلش", "whole drive")))
    return {"text": "\n".join(lines), "kind": "info"}


@skill("clients.create", "clients", ("ساخت عضو جدید", "Create new member"),
       ("نام کاربری، رمز، دسترسی‌ها و پوشه‌های مجاز را مرحله‌به‌مرحله می‌پرسم", "I'll ask for username, password, permissions and folders"),
       icon="➕", need=req_admin, risk="low",
       kw=[(N_CLIENT, V_NEW), (V_NEW, N_CLIENT)],
       extract=lambda t: {"username": extract_name(t)} if extract_name(t) else {},
       steps=[S("username", "text", ("نام کاربری عضو جدید چیست؟", "Username of the new member?"), validate=_v_username(), max=64)]
       + _pw_steps() + [
           S("preset", "choice", ("چه دسترسی‌هایی داشته باشد؟", "What permissions should they have?"), options=_preset_options),
           S("perms_custom", "multi", ("کدام دسترسی‌ها فعال باشند؟ (چندتا را تیک بزن)", "Which permissions? (tick several)"),
             options=_perm_multi_options({}), skip=lambda c: c.d.get("preset") != "custom"),
           S("folder_mode", "choice", ("به کدام پوشه‌ها دسترسی داشته باشد؟", "Which folders can they access?"),
             options=lambda c: [O("all", L("💾 کل فلش", "💾 The whole drive")), O("specific", L("🔒 فقط پوشه‌های مشخص", "🔒 Only specific folders"))]),
           S("folders", "browse", ("پوشه‌های مجاز را انتخاب کن (می‌توانی چند پوشه اضافه کنی):", "Choose the allowed folders (add several if needed):"),
             mode="folders", skip=lambda c: c.d.get("folder_mode") != "specific",
             validate=lambda v, c: v if v else (_ for _ in ()).throw(AErr(L("حداقل یک پوشه لازم است.", "At least one folder is required.")))),
       ],
       summary=lambda c: [L("👤 نام کاربری: ", "👤 Username: ") + c.d["username"],
                          L("🔑 رمز: ", "🔑 Password: ") + (L("ساخته‌شده توسط من (بعد از ساخت نشان می‌دهم)", "generated by me (shown after creation)")
                                                            if c.d.get("pwmode") == "auto" else "••••••"),
                          L("🎛 دسترسی‌ها: ", "🎛 Permissions: ") + _perm_text(_perm_result(c)),
                          L("📁 پوشه‌ها: ", "📁 Folders: ") + (", ".join(c.d.get("folders") or []) if c.d.get("folders") else L("کل فلش", "whole drive"))])
def _run_clients_create(c):
    pw = _final_password(c)
    body = {"username": c.d["username"], "password": pw, "permissions": _perm_result(c),
            "root_folders": c.d.get("folders") or [], "tasks": []}
    api_ok("POST", "/api/client_auth", body=body)
    msg = L("✅ عضو «%s» ساخته شد.", "✅ Member “%s” created.") % c.d["username"]
    if c.d.get("pwmode") == "auto":
        msg += L("\n🔑 رمز: %s\n(همین حالا یادداشتش کن؛ بعدا هم در بخش اعضا قابل دیدن است.)",
                 "\n🔑 Password: %s\n(Write it down now.)") % pw
    return {"text": msg, "log": c.d["username"]}


@skill("clients.edit", "clients", ("ویرایش عضو", "Edit member"),
       ("نام کاربری، رمز، دسترسی‌ها یا پوشه‌های مجاز یک عضو را عوض کن", "Change a member's username, password, permissions or folders"),
       icon="✏️", need=req_admin, risk="low",
       kw=[(N_CLIENT, V_EDIT)],
       steps=[
           S("cid", "choice", ("کدام عضو؟", "Which member?"), options=_client_options,
             empty=("هنوز عضوی نداری.", "You have no members yet.")),
           S("what", "multi", ("چه چیزهایی را عوض کنم؟", "What should I change?"), min=1,
             options=lambda c: [O("username", L("👤 نام کاربری", "👤 Username")), O("password", L("🔑 رمز", "🔑 Password")),
                                O("perms", L("🎛 دسترسی‌ها", "🎛 Permissions")), O("folders", L("📁 پوشه‌های مجاز", "📁 Allowed folders"))]),
           S("username", "text", lambda c: L("نام کاربری جدید؟ (فعلی: %s)", "New username? (current: %s)") % _client(c.d["cid"]).get("username"),
             validate=lambda v, c: _v_username(c.d["cid"])(v, c), max=64, skip=lambda c: "username" not in c.d["what"]),
       ] + [dict(s, skip=(lambda c, _s=s: "password" not in c.d["what"] or (_s["name"] == "password" and c.d.get("pwmode") != "manual")))
            for s in _pw_steps()] + [
           S("preset", "choice", lambda c: L("دسترسی‌های فعلی: %s\nدسترسی جدید؟", "Current: %s\nNew permissions?") % _perm_text(_client(c.d["cid"]).get("permissions") or {}),
             options=_preset_options, skip=lambda c: "perms" not in c.d["what"]),
           S("perms_custom", "multi", ("کدام دسترسی‌ها فعال باشند؟", "Which permissions should be on?"),
             options=_perm_multi_options(lambda c: _client(c.d["cid"]).get("permissions") or {}),
             skip=lambda c: "perms" not in c.d["what"] or c.d.get("preset") != "custom"),
           S("folder_mode", "choice", lambda c: L("پوشه‌های فعلی: %s\nمی‌خواهی چه کنم؟", "Current folders: %s\nWhat now?") %
             (", ".join(_client(c.d["cid"]).get("root_folders") or []) or L("کل فلش", "whole drive")),
             options=lambda c: [O("all", L("💾 برداشتن محدودیت (کل فلش)", "💾 Remove restriction (whole drive)")),
                                O("specific", L("🔒 تعیین پوشه‌های مجاز", "🔒 Set allowed folders"))],
             skip=lambda c: "folders" not in c.d["what"]),
           S("folders", "browse", ("پوشه‌های مجاز را انتخاب کن:", "Choose the allowed folders:"), mode="folders",
             initial=lambda c: list(_client(c.d["cid"]).get("root_folders") or []),
             skip=lambda c: "folders" not in c.d["what"] or c.d.get("folder_mode") != "specific",
             validate=lambda v, c: v if v else (_ for _ in ()).throw(AErr(L("حداقل یک پوشه لازم است.", "At least one folder is required.")))),
       ],
       summary=lambda c: ([L("👤 عضو: ", "👤 Member: ") + _client_name(c.d["cid"])] +
                          ([L("• نام کاربری جدید: ", "• New username: ") + c.d["username"]] if "username" in c.d["what"] else []) +
                          ([L("• رمز: ", "• Password: ") + (L("رمز جدید خودکار", "new generated password") if c.d.get("pwmode") == "auto" else "••••••")] if "password" in c.d["what"] else []) +
                          ([L("• دسترسی‌ها: ", "• Permissions: ") + _perm_text(_perm_result(c))] if "perms" in c.d["what"] else []) +
                          ([L("• پوشه‌ها: ", "• Folders: ") + (", ".join(c.d.get("folders") or []) or L("کل فلش", "whole drive"))] if "folders" in c.d["what"] else [])))
def _run_clients_edit(c):
    body, w = {}, c.d["what"]
    if "username" in w:
        body["username"] = c.d["username"]
    pw = None
    if "password" in w:
        pw = body["password"] = _final_password(c)
    if "perms" in w:
        body["permissions"] = _perm_result(c)
    if "folders" in w:
        body["root_folders"] = (c.d.get("folders") or []) if c.d.get("folder_mode") == "specific" else []
    api_ok("PUT", "/api/client_auth/" + c.d["cid"], body=body)
    msg = L("✅ تغییرات ذخیره شد.", "✅ Changes saved.")
    if pw and c.d.get("pwmode") == "auto":
        msg += L("\n🔑 رمز جدید: %s", "\n🔑 New password: %s") % pw
    return {"text": msg, "log": c.d["cid"]}


@skill("clients.delete", "clients", ("حذف عضو", "Delete member"),
       ("یک عضو را پاک کن (تسک‌هایش بدون مسئول می‌مانند)", "Remove a member (their tasks become unassigned)"),
       icon="🗑", need=req_admin, risk="high",
       kw=[(N_CLIENT, V_DEL)],
       steps=[S("cid", "choice", ("کدام عضو حذف شود؟", "Which member should be deleted?"), options=_client_options,
               empty=("هنوز عضوی نداری.", "You have no members yet."))],
       summary=lambda c: [L("🗑 حذف عضو «%s»", "🗑 Delete member “%s”") % _client_name(c.d["cid"]),
                          L("ورودش برای همیشه بسته می‌شود و تسک‌هایش بدون مسئول می‌شوند.", "They can no longer log in; their tasks become unassigned.")])
def _run_clients_delete(c):
    name = _client_name(c.d["cid"])
    api_ok("DELETE", "/api/client_auth/" + c.d["cid"])
    return {"text": L("✅ عضو «%s» حذف شد.", "✅ Member “%s” deleted.") % name, "log": name}


# ============================================================================
# SKILLS: PROJECTS & TASKS (admin)
# ============================================================================
def _tm():
    return api_ok("GET", "/api/tm/data")


def _projects(active_only=False):
    ps = _tm().get("projects", [])
    return [p for p in ps if p.get("status") != "archived"] if active_only else ps


def _project(pid):
    for p in _projects():
        if p["id"] == pid:
            return p
    raise AErr(L("پروژه پیدا نشد.", "Project not found."))


def _pct(p):
    ts = p.get("tasks", [])
    return int(round(100.0 * sum(1 for t in ts if t.get("status") == "done") / len(ts))) if ts else 0


def _proj_options(active_only=False):
    def f(c):
        return [O(p["id"], "📊 " + p["name"], "%d%% · %d %s · %s" % (_pct(p), len(p.get("tasks", [])), L("تسک", "tasks"), L(*_PSTAT_LBL.get(p.get("status"), ("", "")))))
                for p in _projects(active_only)]
    return f


def _client_names():
    return {cl["id"]: cl["username"] for cl in _tm().get("clients", [])}


COLORS = [("#2563eb", ("آبی", "Blue")), ("#10b981", ("سبز", "Green")), ("#f59e0b", ("نارنجی", "Orange")),
          ("#ef4444", ("قرمز", "Red")), ("#8b5cf6", ("بنفش", "Purple")), ("#64748b", ("خاکستری", "Gray"))]


def _nonempty(v, c):
    v = str(v).strip()
    if not v:
        raise AErr(L("این مورد لازم است.", "This field is required."))
    return v


@skill("projects.overview", "projects", ("وضعیت پروژه‌ها", "Projects overview"),
       ("درصد پیشرفت هر پروژه و تسک‌های عقب‌افتاده", "Progress of each project and overdue tasks"),
       icon="📈", need=req_admin,
       kw=[(N_PROJECT, V_LIST), (_rx(["پیشرفت", "وضعیت پروژه", "progress", "overview", "projects"]),)])
def _run_overview(c):
    d = _tm()
    ps = d.get("projects", [])
    if not ps:
        return {"text": L("هنوز پروژه‌ای نداری. «ساخت پروژه» را بزن.", "No projects yet."), "kind": "info"}
    today = datetime.date.today().isoformat()
    names = {x["id"]: x["username"] for x in d.get("clients", [])}
    lines, late = [], []
    for p in ps:
        ts = p.get("tasks", [])
        lines.append("📊 %s — %d%% (%d/%d) · %s%s" % (p["name"], _pct(p), sum(1 for t in ts if t.get("status") == "done"), len(ts),
                                                    L(*_PSTAT_LBL.get(p.get("status"), ("", ""))), (" · ⏰ " + p["due"]) if p.get("due") else ""))
        for t in ts:
            if t.get("due") and t["due"] < today and t.get("status") != "done" and p.get("status") != "archived":
                late.append("  ⚠️ %s (%s) — %s %s" % (t["title"], p["name"], names.get(t.get("assignee_id"), L("بدون مسئول", "unassigned")), t["due"]))
    if late:
        lines.append(L("\n⏰ تسک‌های عقب‌افتاده:", "\n⏰ Overdue tasks:"))
        lines.extend(late[:15])
    return {"text": "\n".join(lines), "kind": "info"}


@skill("projects.create", "projects", ("ساخت پروژه", "Create project"),
       ("یک پروژه‌ی جدید با نام، رنگ و موعد", "A new project with name, color and due date"),
       icon="🆕", need=req_admin, risk="low",
       kw=[(N_PROJECT, V_NEW)],
       extract=lambda t: {"name": extract_name(t)} if extract_name(t) else {},
       steps=[
           S("name", "text", ("اسم پروژه چیست؟", "Project name?"), validate=_nonempty, max=80),
           S("description", "text", ("توضیح کوتاه (اختیاری):", "Short description (optional):"), optional=True, default="", max=1000),
           S("color", "choice", ("رنگ پروژه؟", "Project color?"), options=lambda c: [O(h, L(*n)) for h, n in COLORS], optional=True, default="#2563eb"),
           S("due", "date", ("موعد پروژه؟ (مثلا 2026-05-01 یا 1405/02/11 یا «+30»؛ اختیاری)", "Due date? (e.g. 2026-05-01 or +30; optional)"),
             optional=True, default=""),
       ],
       summary=lambda c: [L("📊 پروژه: ", "📊 Project: ") + c.d["name"],
                          L("📝 توضیح: ", "📝 Description: ") + (c.d.get("description") or "—"),
                          L("🎨 رنگ: ", "🎨 Color: ") + (c.d.get("color") or "#2563eb"),
                          L("⏰ موعد: ", "⏰ Due: ") + (c.d.get("due") or "—")])
def _run_project_create(c):
    api_ok("POST", "/api/tm/projects", body={"name": c.d["name"], "description": c.d.get("description") or "",
                                              "color": c.d.get("color") or "#2563eb", "due": c.d.get("due") or ""})
    return {"text": L("✅ پروژه‌ی «%s» ساخته شد. حالا می‌توانی برایش تسک بسازی.", "✅ Project “%s” created.") % c.d["name"], "log": c.d["name"]}


@skill("projects.edit", "projects", ("ویرایش پروژه", "Edit project"),
       ("نام، توضیح، وضعیت (فعال/متوقف/بایگانی)، رنگ یا موعد", "Name, description, status, color or due date"),
       icon="✏️", need=req_admin, risk="low",
       kw=[(N_PROJECT, V_EDIT), (N_PROJECT, _rx(["بایگانی", "archive", "متوقف", "hold"]))],
       steps=[
           S("pid", "choice", ("کدام پروژه؟", "Which project?"), options=_proj_options(), empty=("پروژه‌ای نداری.", "No projects.")),
           S("what", "multi", ("چه چیزی را عوض کنم؟", "What should I change?"), min=1,
             options=lambda c: [O("name", L("نام", "Name")), O("description", L("توضیح", "Description")), O("status", L("وضعیت", "Status")),
                                O("color", L("رنگ", "Color")), O("due", L("موعد", "Due date"))]),
           S("name", "text", lambda c: L("نام جدید؟ (فعلی: %s)", "New name? (current: %s)") % _project(c.d["pid"])["name"],
             validate=_nonempty, max=80, skip=lambda c: "name" not in c.d["what"]),
           S("description", "text", ("توضیح جدید؟ (برای خالی کردن - بفرست)", "New description? (send - to clear)"), max=1000,
             skip=lambda c: "description" not in c.d["what"]),
           S("status", "choice", ("وضعیت جدید؟", "New status?"), options=lambda c: [O(k, L(*v)) for k, v in _PSTAT_LBL.items()],
             skip=lambda c: "status" not in c.d["what"]),
           S("color", "choice", ("رنگ جدید؟", "New color?"), options=lambda c: [O(h, L(*n)) for h, n in COLORS], skip=lambda c: "color" not in c.d["what"]),
           S("due", "date", ("موعد جدید؟ (برای برداشتن موعد: ندارد)", "New due date? (send “none” to clear)"), optional=True, default="",
             skip=lambda c: "due" not in c.d["what"]),
       ],
       summary=lambda c: ([L("📊 پروژه: ", "📊 Project: ") + _project(c.d["pid"])["name"]] +
                          [("• %s: %s" % (k, ("—" if c.d.get(k) in ("-", "") else c.d.get(k)))) for k in
                           ("name", "description", "status", "color", "due") if k in c.d["what"]]))
def _run_project_edit(c):
    body = {}
    for k in c.d["what"]:
        v = c.d.get(k)
        body[k] = "" if v == "-" else v
    api_ok("PUT", "/api/tm/projects/" + c.d["pid"], body=body)
    return {"text": L("✅ پروژه به‌روزرسانی شد.", "✅ Project updated."), "log": c.d["pid"]}


@skill("projects.delete", "projects", ("حذف پروژه", "Delete project"),
       ("پروژه را با همه‌ی تسک‌هایش پاک کن", "Delete a project with all its tasks"),
       icon="🗑", need=req_admin, risk="high",
       kw=[(N_PROJECT, V_DEL)],
       steps=[S("pid", "choice", ("کدام پروژه حذف شود؟", "Which project?"), options=_proj_options(), empty=("پروژه‌ای نداری.", "No projects."))],
       summary=lambda c: [L("🗑 حذف پروژه‌ی «%s» با %d تسک", "🗑 Delete project “%s” with %d task(s)") %
                          (_project(c.d["pid"])["name"], len(_project(c.d["pid"]).get("tasks", []))),
                          L("برای همیشه پاک می‌شود. اگر فقط می‌خواهی کنار برود، «بایگانی» بهتر است.", "This is permanent. Consider archiving instead.")])
def _run_project_delete(c):
    nm = _project(c.d["pid"])["name"]
    api_ok("DELETE", "/api/tm/projects/" + c.d["pid"])
    return {"text": L("✅ پروژه‌ی «%s» حذف شد.", "✅ Project “%s” deleted.") % nm, "log": nm}


def _assignee_options(c):
    return [O(cid, "👤 " + nm) for cid, nm in sorted(_client_names().items(), key=lambda kv: kv[1].lower())]


@skill("tasks.create", "projects", ("ساخت تسک", "Create task"),
       ("یک کار جدید در پروژه بساز و به عضو(ها) بسپار", "Create a task in a project and assign it to member(s)"),
       icon="➕", need=req_admin, risk="low",
       kw=[(N_TASK, V_NEW), (V_NEW, N_TASK)],
       extract=lambda t: {"title": extract_name(t)} if extract_name(t) else {},
       steps=[
           S("pid", "choice", ("تسک در کدام پروژه ساخته شود؟", "Which project?"), options=_proj_options(True),
             empty=("اول یک پروژه بساز (ساخت پروژه).", "Create a project first.")),
           S("title", "text", ("عنوان تسک؟", "Task title?"), validate=_nonempty, max=140),
           S("description", "text", ("توضیح (اختیاری):", "Description (optional):"), optional=True, default="", max=2000),
           S("priority", "choice", ("اولویت؟", "Priority?"), options=lambda c: [O(k, L(*v)) for k, v in _PRIO_LBL.items()], optional=True, default="medium"),
           S("due", "date", ("موعد؟ (مثلا فردا، +7، 2026-05-01 یا 1405/02/11؛ اختیاری)", "Due date? (tomorrow, +7, 2026-05-01; optional)"), optional=True, default=""),
           S("assignees", "multi", ("به چه کسی بسپارم؟ (می‌توانی چند نفر را انتخاب کنی؛ برای هرکدام یک تسک جدا ساخته می‌شود)",
                                    "Assign to whom? (one task per person)"),
             options=_assignee_options, optional=True, default=lambda c: []),
       ],
       summary=lambda c: [L("📊 پروژه: ", "📊 Project: ") + _project(c.d["pid"])["name"], L("📝 تسک: ", "📝 Task: ") + c.d["title"],
                          L("⚡ اولویت: ", "⚡ Priority: ") + plbl(c.d.get("priority") or "medium"), L("⏰ موعد: ", "⏰ Due: ") + (c.d.get("due") or "—"),
                          L("👥 مسئول: ", "👥 Assignees: ") + (", ".join(_client_names().get(i, "?") for i in c.d.get("assignees") or []) or L("بدون مسئول", "unassigned"))])
def _run_task_create(c):
    res = api_ok("POST", "/api/tm/projects/%s/tasks" % c.d["pid"],
                 body={"title": c.d["title"], "description": c.d.get("description") or "", "priority": c.d.get("priority") or "medium",
                       "due": c.d.get("due") or "", "assignee_ids": c.d.get("assignees") or []})
    return {"text": L("✅ %d تسک ساخته شد.", "✅ %d task(s) created.") % len(res.get("tasks", [])), "log": c.d["title"]}


def _task_options(c):
    p = _project(c.d["pid"])
    names = _client_names()
    return [O(t["id"], "%s  (%s)" % (t["title"], slbl(t.get("status", "todo"))),
              "%s · %s" % (names.get(t.get("assignee_id"), L("بدون مسئول", "unassigned")), plbl(t.get("priority", "medium"))))
            for t in p.get("tasks", [])]


def _task(c):
    for t in _project(c.d["pid"]).get("tasks", []):
        if t["id"] == c.d.get("tid"):
            return t
    raise AErr(L("تسک پیدا نشد.", "Task not found."))


@skill("tasks.list", "projects", ("لیست تسک‌ها", "List tasks"),
       ("تسک‌ها را بر اساس عضو یا وضعیت ببین", "See tasks by member or status"),
       icon="🧾", need=req_admin,
       kw=[(N_TASK, V_LIST)],
       steps=[
           S("filter", "choice", ("کدام تسک‌ها را نشان بدهم؟", "Which tasks?"),
             options=lambda c: [O("all", L("همه", "All")), O("open", L("فقط انجام‌نشده‌ها", "Only open")), O("late", L("عقب‌افتاده‌ها", "Overdue")),
                                O("member", L("تسک‌های یک عضو", "A member's tasks"))]),
           S("member", "choice", ("کدام عضو؟", "Which member?"), options=_assignee_options, skip=lambda c: c.d.get("filter") != "member"),
       ])
def _run_tasks_list(c):
    d = _tm()
    names = {x["id"]: x["username"] for x in d.get("clients", [])}
    today = datetime.date.today().isoformat()
    lines, n = [], 0
    for p in d.get("projects", []):
        if p.get("status") == "archived":
            continue
        rows = []
        for t in p.get("tasks", []):
            f = c.d["filter"]
            if f == "open" and t.get("status") == "done":
                continue
            if f == "late" and not (t.get("due") and t["due"] < today and t.get("status") != "done"):
                continue
            if f == "member" and t.get("assignee_id") != c.d.get("member"):
                continue
            ic = {"todo": "⬜", "in_progress": "🟨", "done": "✅"}.get(t.get("status"), "•")
            rows.append("  %s %s — %s%s" % (ic, t["title"], names.get(t.get("assignee_id"), L("بدون مسئول", "unassigned")),
                                           (" · ⏰ " + t["due"]) if t.get("due") else ""))
        if rows:
            lines.append("📊 " + p["name"])
            lines.extend(rows[:40])
            n += len(rows)
    return {"text": "\n".join(lines) if lines else L("موردی پیدا نشد.", "Nothing found."), "kind": "info"}


@skill("tasks.update", "projects", ("ویرایش تسک", "Edit task"),
       ("وضعیت، اولویت، موعد، مسئول یا عنوان یک تسک را عوض کن", "Change a task's status, priority, due date, assignee or title"),
       icon="✏️", need=req_admin, risk="low",
       kw=[(N_TASK, V_EDIT), (N_TASK, _rx(["انجام شد", "تموم", "done", "complete", "finish"]))],
       steps=[
           S("pid", "choice", ("کدام پروژه؟", "Which project?"), options=_proj_options(), empty=("پروژه‌ای نداری.", "No projects.")),
           S("tid", "choice", ("کدام تسک؟", "Which task?"), options=_task_options, empty=("این پروژه تسکی ندارد.", "This project has no tasks.")),
           S("what", "multi", ("چه چیزی را عوض کنم؟", "What should I change?"), min=1,
             options=lambda c: [O("status", L("وضعیت", "Status")), O("priority", L("اولویت", "Priority")), O("due", L("موعد", "Due date")),
                                O("assignee_id", L("مسئول", "Assignee")), O("title", L("عنوان", "Title")), O("description", L("توضیح", "Description"))]),
           S("status", "choice", ("وضعیت جدید؟", "New status?"), options=lambda c: [O(k, slbl(k)) for k in ("todo", "in_progress", "done")],
             skip=lambda c: "status" not in c.d["what"]),
           S("priority", "choice", ("اولویت جدید؟", "New priority?"), options=lambda c: [O(k, L(*v)) for k, v in _PRIO_LBL.items()],
             skip=lambda c: "priority" not in c.d["what"]),
           S("due", "date", ("موعد جدید؟ (برای برداشتن: ندارد)", "New due date? (“none” to clear)"), optional=True, default="",
             skip=lambda c: "due" not in c.d["what"]),
           S("assignee_id", "choice", ("به چه کسی بسپارم؟", "Assign to?"),
             options=lambda c: [O("__none__", L("— بدون مسئول —", "— unassigned —"))] + _assignee_options(c),
             skip=lambda c: "assignee_id" not in c.d["what"]),
           S("title", "text", ("عنوان جدید؟", "New title?"), validate=_nonempty, max=140, skip=lambda c: "title" not in c.d["what"]),
           S("description", "text", ("توضیح جدید؟ (- = خالی)", "New description? (- = clear)"), max=2000, skip=lambda c: "description" not in c.d["what"]),
       ],
       summary=lambda c: ([L("🧾 تسک: ", "🧾 Task: ") + _task(c)["title"]] +
                          [("• %s: %s" % (k, ("—" if c.d.get(k) in ("-", "", "__none__") else c.d.get(k)))) for k in
                           ("status", "priority", "due", "assignee_id", "title", "description") if k in c.d["what"]]))
def _run_task_update(c):
    body = {}
    for k in c.d["what"]:
        v = c.d.get(k)
        body[k] = None if v == "__none__" else ("" if v == "-" else v)
    api_ok("PUT", "/api/tm/projects/%s/tasks/%s" % (c.d["pid"], c.d["tid"]), body=body)
    return {"text": L("✅ تسک به‌روزرسانی شد.", "✅ Task updated."), "log": c.d["tid"]}


@skill("tasks.delete", "projects", ("حذف تسک", "Delete task"),
       ("یک تسک را پاک کن", "Delete a task"),
       icon="🗑", need=req_admin, risk="high",
       kw=[(N_TASK, V_DEL)],
       steps=[
           S("pid", "choice", ("از کدام پروژه؟", "From which project?"), options=_proj_options(), empty=("پروژه‌ای نداری.", "No projects.")),
           S("tid", "choice", ("کدام تسک حذف شود؟", "Which task?"), options=_task_options, empty=("این پروژه تسکی ندارد.", "This project has no tasks.")),
       ],
       summary=lambda c: [L("🗑 حذف تسک «%s»", "🗑 Delete task “%s”") % _task(c)["title"], L("برای همیشه پاک می‌شود.", "This is permanent.")])
def _run_task_delete(c):
    t = _task(c)["title"]
    api_ok("DELETE", "/api/tm/projects/%s/tasks/%s" % (c.d["pid"], c.d["tid"]))
    return {"text": L("✅ تسک «%s» حذف شد.", "✅ Task “%s” deleted.") % t, "log": t}


# ============================================================================
# SKILLS: SETTINGS (admin)
# ============================================================================
def _gsettings():
    return N("load_settings")()


@skill("settings.perms", "settings", ("دسترسی‌های عمومی", "Global permissions"),
       ("چه کارهایی (حذف، آپلود، دانلود ...) برای همه مجاز باشد", "What everyone may do (delete, upload, download…)"),
       icon="🎛", need=req_admin, risk="low",
       kw=[(_rx(["دسترسی عمومی", "تنظیمات دسترسی", "تنظیمات فایل", "global permission", "file settings", "permissions"]),),
           (_rx(["غیرفعال", "فعال", "ببند", "باز کن", "disable", "enable", "turn off", "turn on"]), _rx(["حذف", "آپلود", "دانلود", "delete", "upload", "download", "rename", "جستجو", "search"]))],
       steps=[S("on", "multi", ("کدام قابلیت‌ها برای همه فعال باشند؟ (تیک‌دارها فعال می‌شوند، بقیه خاموش)",
                                "Which features should be ON for everyone? (unticked = off)"),
                options=lambda c: [O(k, plabel(k), selected=bool(_gsettings().get(k, True))) for k in PERM_LABELS])],
       summary=lambda c: [(("✅ " if k in c.d["on"] else "❌ ") + plabel(k)) for k in PERM_LABELS] +
                         [L("توجه: اعضایی که دسترسی اختصاصی دارند از تنظیم خودشان پیروی می‌کنند.", "Note: members with their own permissions follow those.")])
def _run_settings_perms(c):
    api_ok("POST", "/api/settings/file", body={k: (k in c.d["on"]) for k in PERM_LABELS})
    return {"text": L("✅ دسترسی‌های عمومی ذخیره شد.", "✅ Global permissions saved."), "log": ",".join(c.d["on"])}


def _v_pass_new(v, c):
    if len(v) < 8:
        raise AErr(L("رمز باید حداقل ۸ نویسه باشد.", "Password must be at least 8 characters."))
    return v


@skill("settings.admin", "settings", ("نام کاربری و رمز مدیر", "Admin username & password"),
       ("ورود مدیر را عوض کن (همه‌ی نشست‌ها بسته می‌شود)", "Change the admin login (all sessions are signed out)"),
       icon="🔐", need=req_admin, risk="high",
       kw=[(_rx(["رمز مدیر", "رمز ادمین", "پسورد", "رمز عبور", "رمز", "password", "admin login", "credential"]), V_EDIT),
           (_rx(["رمز مدیر", "رمز ادمین", "admin password", "change password"]),)],
       steps=[
           S("user", "text", lambda c: L("نام کاربری جدید مدیر؟ (فعلی: %s)", "New admin username? (current: %s)") % c.ident["name"],
             validate=_nonempty, default=lambda c: c.ident["name"], max=64),
           S("pw", "password", ("رمز جدید (حداقل ۸ نویسه):", "New password (min 8 chars):"), validate=_v_pass_new),
           S("pw2", "password", ("رمز را دوباره بنویس:", "Repeat the password:"),
             validate=lambda v, c: v if v == c.d.get("pw") else (_ for _ in ()).throw(AErr(L("دو رمز یکی نیستند.", "The passwords do not match.")))),
       ],
       summary=lambda c: [L("👤 نام کاربری مدیر: ", "👤 Admin username: ") + c.d["user"], L("🔑 رمز: ••••••••", "🔑 Password: ••••••••"),
                          L("⚠️ بعد از ذخیره، همه‌ی نشست‌ها (از جمله همین) بسته می‌شود و باید با اطلاعات جدید وارد شوی.",
                            "⚠️ All sessions (including this one) will be signed out.")])
def _run_settings_admin(c):
    api_ok("POST", "/api/settings/admin", body={"admin_user": c.d["user"], "admin_pass": c.d["pw"]})
    c.d.pop("pw", None)
    c.d.pop("pw2", None)
    return {"text": L("✅ ورود مدیر تغییر کرد. صفحه برای ورود دوباره باز می‌شود.", "✅ Admin login changed. Reloading to sign in again."),
            "actions": [{"type": "relogin"}], "log": "admin credentials"}


@skill("settings.hotspot", "settings", ("نام و رمز هات‌اسپات", "Hotspot name & password"),
       ("اسم و رمز وای‌فای خود دستگاه را عوض کن", "Change the device's own Wi-Fi name/password"),
       icon="📡", need=req_admin, risk="high",
       kw=[(_rx(["هات اسپات", "هاتاسپات", "hotspot", "wifi دستگاه", "وای فای دستگاه"]),)],
       steps=[
           S("ssid", "text", lambda c: L("اسم جدید هات‌اسپات؟ (فعلی: %s)", "New hotspot name? (current: %s)") % _gsettings().get("hotspot_ssid"),
             validate=lambda v, c: v if 0 < len(v.encode("utf-8")) <= 32 else (_ for _ in ()).throw(AErr(L("اسم باید ۱ تا ۳۲ بایت باشد.", "Name must be 1–32 bytes."))),
             default=lambda c: _gsettings().get("hotspot_ssid"), max=32),
           S("psk", "password", ("رمز جدید هات‌اسپات (حداقل ۸ نویسه)؛ برای نگه‌داشتن رمز فعلی «رد کردن» را بزن:",
                                  "New hotspot password (min 8). Skip to keep the current one:"),
             validate=_v_pass_new, optional=True, default=None),
       ],
       summary=lambda c: [L("📡 اسم: ", "📡 Name: ") + c.d["ssid"], L("🔑 رمز: ", "🔑 Password: ") + (L("تغییر می‌کند", "will change") if c.d.get("psk") else L("بدون تغییر", "unchanged")),
                          L("⚠️ اگر الان با همین هات‌اسپات وصلی، ارتباط قطع می‌شود؛ با اسم/رمز جدید دوباره وصل شو.",
                            "⚠️ If you are connected through this hotspot you will be disconnected; reconnect with the new details.")])
def _run_settings_hotspot(c):
    body = {"hotspot_ssid": c.d["ssid"]}
    if c.d.get("psk"):
        body["hotspot_psk"] = c.d["psk"]
    c.d["psk"] = None
    api_ok("POST", "/api/settings/hotspot", body=body)
    return {"text": L("✅ تنظیمات هات‌اسپات ذخیره و اعمال شد.", "✅ Hotspot settings saved and applied."), "log": "hotspot"}


@skill("settings.net_status", "settings", ("وضعیت شبکه", "Network status"),
       ("حالت فعلی (هات‌اسپات/وای‌فای) و آدرس IP", "Current mode (hotspot/Wi-Fi) and IP address"),
       icon="📶", need=req_admin,
       kw=[(_rx(["وضعیت شبکه", "آی پی", "ip", "network status", "شبکه"]),)])
def _run_net_status(c):
    d = api_ok("GET", "/api/network_status")
    mode = {"hotspot": L("هات‌اسپات خود دستگاه", "Device hotspot"), "wifi": L("متصل به وای‌فای", "Connected to Wi-Fi"),
            "disconnected": L("قطع", "Disconnected")}
    want = {"hotspot": L("هات‌اسپات", "Hotspot"), "wifi": L("وای‌فای", "Wi-Fi")}
    stat = {"connected": L("متصل", "Connected"), "disconnected": L("قطع", "Disconnected")}
    return {"text": "\n".join([L("📶 حالت فعلی: ", "📶 Current mode: ") + mode.get(d.get("actual_mode"), str(d.get("actual_mode"))),
                               L("🎯 حالت تنظیم‌شده: ", "🎯 Configured mode: ") + want.get(d.get("desired_mode"), str(d.get("desired_mode"))),
                               "🌐 IP: " + str(d.get("ip") or "—"),
                               L("وضعیت: ", "Status: ") + stat.get(d.get("status"), str(d.get("status")))]), "kind": "info"}


def _wifi_options(c):
    if "wifi" not in c.st["cache"]:
        try:
            d = api_ok("GET", "/api/wifi_scan")
            c.st["cache"]["wifi"] = d.get("networks", [])[:25]
        except AErr:          # scanning is optional: fall back to typing the name
            c.st["cache"]["wifi"] = []
    opts = [O("w:" + n["ssid"], "📶 " + n["ssid"], "%s%%" % n["signal"]) for n in c.st["cache"]["wifi"]]
    opts.append(O("__manual__", L("✍️ اسم شبکه را خودم می‌نویسم", "✍️ I'll type the network name")))
    return opts


def _ssid_of(c, key="ssid_pick", manual="ssid_manual"):
    p = c.d.get(key)
    if p == "__manual__":
        return c.d.get(manual, "")
    return str(p or "")[2:] if str(p).startswith("w:") else str(p or "")


@skill("settings.network", "settings", ("تغییر حالت شبکه", "Switch network mode"),
       ("بین هات‌اسپات دستگاه و وای‌فای خانه/محل جابه‌جا شو", "Switch between the device hotspot and your Wi-Fi"),
       icon="🔀", need=req_admin, risk="high",
       kw=[(_rx(["شبکه", "وای فای", "wifi", "wi-fi", "network"]), V_EDIT), (_rx(["وصل شو", "وصل کن", "connect to", "switch to"]),)],
       steps=[
           S("mode", "choice", ("دستگاه در چه حالتی کار کند؟", "Which mode should the device use?"),
             options=lambda c: [O("hotspot", L("📡 هات‌اسپات خود دستگاه", "📡 Its own hotspot")), O("wifi", L("🏠 وصل به وای‌فای موجود", "🏠 Connect to an existing Wi-Fi"))]),
           S("ssid_pick", "choice", ("کدام وای‌فای؟ (اسکن می‌کنم؛ چند ثانیه صبر کن)", "Which Wi-Fi? (scanning, please wait)"),
             options=_wifi_options, skip=lambda c: c.d.get("mode") != "wifi"),
           S("ssid_manual", "text", ("اسم شبکه را بنویس:", "Type the network name:"), validate=_nonempty, max=32,
             skip=lambda c: c.d.get("mode") != "wifi" or c.d.get("ssid_pick") != "__manual__"),
           S("wpsk", "password", ("رمز وای‌فای (اگر شبکه رمز ندارد «رد کردن»):", "Wi-Fi password (skip if it's an open network):"),
             optional=True, default="", skip=lambda c: c.d.get("mode") != "wifi"),
       ],
       summary=lambda c: ([L("🔀 حالت جدید: ", "🔀 New mode: ") + (L("هات‌اسپات", "Hotspot") if c.d["mode"] == "hotspot" else L("وای‌فای", "Wi-Fi"))] +
                          ([L("📶 شبکه: ", "📶 Network: ") + _ssid_of(c)] if c.d["mode"] == "wifi" else []) +
                          [L("⚠️ ارتباط فعلی تو با دستگاه قطع می‌شود و باید دوباره (با IP/شبکه‌ی جدید) وصل شوی. اگر وای‌فای وصل نشود، دستگاه خودکار به هات‌اسپات برمی‌گردد.",
                             "⚠️ You will be disconnected and must reconnect. If Wi-Fi fails, the device falls back to its hotspot.")]))
def _run_settings_network(c):
    body = {"network_mode": c.d["mode"], "wifi_ssid": _ssid_of(c) if c.d["mode"] == "wifi" else "", "wifi_psk": c.d.get("wpsk") or ""}
    c.d["wpsk"] = ""
    api_ok("POST", "/api/settings/network", body=body)
    return {"text": L("✅ تنظیمات شبکه اعمال شد. اگر ارتباطت قطع شد، با شبکه‌ی جدید وصل شو و صفحه را دوباره باز کن.",
                      "✅ Network settings applied. If you got disconnected, reconnect and reload."), "log": body["network_mode"]}


@skill("settings.guest", "settings", ("پوشه‌ی مهمان (بدون ورود)", "Guest folder (no login)"),
       ("یک پوشه را برای آپلود/دانلود بدون نام‌کاربری در دسترس بگذار", "Share one folder for upload/download without a login"),
       icon="🎟", need=req_admin, risk=lambda c: "high" if c.d.get("enabled") else "low",
       kw=[(_rx(["مهمان", "guest"]),)],
       steps=[
           S("enabled", "yesno", lambda c: L("وضعیت فعلی: %s\nدسترسی مهمان فعال باشد؟", "Currently: %s\nEnable guest access?") %
             (L("فعال (پوشه: %s)", "ON (folder: %s)") % (_gsettings().get("guest_folder") or "?") if _gsettings().get("guest_enabled") else L("غیرفعال", "OFF"))),
           S("folder", "browse", ("پوشه‌ی مهمان کدام باشد؟ (فقط همین پوشه برای مهمان دیده می‌شود)", "Which folder should guests see?"),
             mode="folder", skip=lambda c: not c.d.get("enabled"),
             validate=lambda v, c: v if v != "/" else (_ for _ in ()).throw(AErr(L("کل فلش را نمی‌شود مهمان کرد؛ یک پوشه‌ی مشخص انتخاب کن.", "Pick a specific folder, not the whole drive.")))),
           S("gup", "yesno", ("مهمان‌ها بتوانند فایل آپلود کنند؟", "May guests upload files?"), skip=lambda c: not c.d.get("enabled")),
           S("gdown", "yesno", ("مهمان‌ها بتوانند فایل دانلود کنند؟", "May guests download files?"), skip=lambda c: not c.d.get("enabled")),
       ],
       summary=lambda c: ([L("🎟 مهمان: ", "🎟 Guest: ") + (L("فعال", "ON") if c.d["enabled"] else L("غیرفعال", "OFF"))] +
                          ([L("📁 پوشه: ", "📁 Folder: ") + c.d["folder"], L("⬆️ آپلود: ", "⬆️ Upload: ") + ("✅" if c.d["gup"] else "❌"),
                            L("⬇️ دانلود: ", "⬇️ Download: ") + ("✅" if c.d["gdown"] else "❌"),
                            L("⚠️ هر کسی که به شبکه‌ی دستگاه وصل شود می‌تواند بدون رمز از این پوشه استفاده کند.", "⚠️ Anyone on the device's network can use this folder without a password.")]
                           if c.d["enabled"] else [])))
def _run_settings_guest(c):
    s = _gsettings()
    body = {"guest_enabled": bool(c.d["enabled"]),
            "guest_folder": c.d["folder"] if c.d["enabled"] else s.get("guest_folder", ""),
            "guest_allow_upload": bool(c.d.get("gup", s.get("guest_allow_upload"))),
            "guest_allow_download": bool(c.d.get("gdown", s.get("guest_allow_download")))}
    api_ok("POST", "/api/settings/guest", body=body)
    return {"text": L("✅ تنظیمات مهمان ذخیره شد.", "✅ Guest settings saved."), "log": "guest=%s" % body["guest_enabled"]}


# ============================================================================
# SKILLS: SYSTEM (admin)
# ============================================================================
def _log_users(c):
    if "logusers" not in c.st["cache"]:
        ents = api_ok("GET", "/api/activity_log").get("entries", [])
        c.st["cache"]["logusers"] = sorted({e.get("username") or "" for e in ents})
        c.st["cache"]["logents"] = ents
    return c.st["cache"]["logusers"]


_ACTION_FA = {"delete": ("حذف", "delete"), "upload": ("آپلود", "upload"), "rename": ("تغییر نام", "rename"),
              "mkdir": ("ساخت پوشه", "create folder"), "search": ("جستجو", "search"), "download": ("دانلود", "download"),
              "download_zip": ("دانلود zip", "download zip"), "task created": ("ساخت تسک", "task created"),
              "project created": ("ساخت پروژه", "project created"), "project deleted": ("حذف پروژه", "project deleted"),
              "task todo": ("تسک → انجام نشده", "task → to do"), "task in_progress": ("تسک → در حال انجام", "task → in progress"),
              "task done": ("تسک → انجام شد", "task → done")}


def _action_label(a):
    key = a.strip().lower()
    if key in _ACTION_FA:
        return L(*_ACTION_FA[key])
    if key.startswith("assistant:"):
        sk = SKILLS.get(a.split(":", 1)[1].strip())
        return L("دستیار: ", "Assistant: ") + (tx(sk["title"]) if sk else a.split(":", 1)[1].strip())
    return a


@skill("log.view", "system", ("گزارش فعالیت‌ها", "Activity log"),
       ("چه کسی چه کاری کرده؛ با فیلتر کاربر", "Who did what, with a user filter"),
       icon="📜", need=req_admin,
       kw=[(_rx(["لاگ", "گزارش", "تاریخچه", "فعالیت", "log", "activity", "history", "audit"]),)],
       steps=[
           S("who", "choice", ("فعالیت چه کسی را نشان بدهم؟", "Whose activity?"),
             options=lambda c: [O("__all__", L("👥 همه", "👥 Everyone"))] + [O("u:" + u, "👤 " + (u or L("مدیر/ناشناس", "admin/unknown"))) for u in _log_users(c)]),
           S("count", "choice", ("چند مورد آخر؟", "How many recent entries?"),
             options=lambda c: [O(str(n), str(n)) for n in (10, 25, 50)]),
       ])
def _run_log_view(c):
    _log_users(c)
    ents = c.st["cache"]["logents"]
    if c.d["who"] != "__all__":
        u = c.d["who"][2:]
        ents = [e for e in ents if (e.get("username") or "") == u]
    ents = ents[: int(c.d["count"])]
    if not ents:
        return {"text": L("📜 موردی ثبت نشده.", "📜 No entries."), "kind": "info"}
    lines = [L("📜 %d مورد آخر:", "📜 Last %d:") % len(ents)]
    for e in ents:
        lines.append("%s · %s · %s %s" % (e.get("time", ""), e.get("username") or L("مدیر/ناشناس", "admin"),
                                          _action_label(str(e.get("action", ""))), short(e.get("path", ""), 70)))
    return {"text": "\n".join(lines), "kind": "info"}


@skill("log.clear", "system", ("پاک کردن گزارش فعالیت", "Clear activity log"),
       ("کل تاریخچه‌ی فعالیت‌ها را پاک کن", "Erase the whole activity history"),
       icon="🧹", need=req_admin, risk="high",
       kw=[(_rx(["لاگ", "گزارش", "تاریخچه", "log", "history"]), V_DEL)],
       summary=lambda c: [L("🧹 کل گزارش فعالیت‌ها برای همیشه پاک می‌شود.", "🧹 The entire activity log will be erased.")])
def _run_log_clear(c):
    api_ok("DELETE", "/api/activity_log")
    return {"text": L("✅ گزارش فعالیت پاک شد.", "✅ Activity log cleared."), "log": "clear"}


def _update_wifi_options(c):
    opts = []
    s = _gsettings()
    if s.get("wifi_ssid"):
        opts.append(O("saved", L("💾 همان وای‌فای ذخیره‌شده: ", "💾 The saved Wi-Fi: ") + s["wifi_ssid"]))
    return opts + _wifi_options(c)


@skill("system.update", "system", ("به‌روزرسانی نرم‌افزار", "Update software"),
       ("برنامه را از اینترنت به‌روز کن (دستگاه ریستارت می‌شود)", "Update the program from the internet (device reboots)"),
       icon="🔄", need=req_admin, risk="high",
       kw=[(_rx(["آپدیت", "بروزرسانی", "به روزرسانی", "بروز رسانی", "update", "upgrade", "new version", "نسخه جدید"]),)],
       steps=[
           S("ssid_pick", "choice", ("برای دانلود آپدیت باید دستگاه به اینترنت وصل شود. از کدام وای‌فای استفاده کنم؟", "The device needs internet to update. Which Wi-Fi?"),
             options=_update_wifi_options),
           S("ssid_manual", "text", ("اسم شبکه را بنویس:", "Type the network name:"), validate=_nonempty, max=32,
             skip=lambda c: c.d.get("ssid_pick") != "__manual__"),
           S("wpsk", "password", ("رمز این وای‌فای (اگر ندارد «رد کردن»):", "Wi-Fi password (skip if open):"), optional=True, default="",
             skip=lambda c: c.d.get("ssid_pick") == "saved"),
           S("word", "confirmtext", ("برای اطمینان نهایی، کلمه‌ی UPDATE را تایپ کن:", "As a final safeguard, type the word UPDATE:"), expected="UPDATE"),
       ],
       summary=lambda c: [L("🔄 دانلود نسخه‌ی جدید از: ", "🔄 Download new version from: ") + (urlparse(N("DEFAULT_SETTINGS").get("update_url", "")).netloc or "?"),
                          L("📶 وای‌فای: ", "📶 Wi-Fi: ") + (_gsettings().get("wifi_ssid") if c.d.get("ssid_pick") == "saved" else _ssid_of(c)),
                          L("⚠️ هات‌اسپات خاموش می‌شود (ارتباطت قطع می‌شود)، فایل برنامه جایگزین می‌شود و دستگاه ریستارت می‌شود؛ حدود ۱–۲ دقیقه بعد دوباره وصل شو.",
                            "⚠️ The hotspot goes down (you get disconnected), the program file is replaced and the device reboots; reconnect in 1–2 minutes.")])
def _run_update(c):
    s = _gsettings()
    if c.d.get("ssid_pick") == "saved":
        ssid, psk = s.get("wifi_ssid", ""), s.get("wifi_psk", "")
    else:
        ssid, psk = _ssid_of(c), c.d.get("wpsk") or ""
    if not ssid:
        raise AErr(L("بدون وای‌فای نمی‌شود آپدیت کرد (هات‌اسپات خاموش می‌شد و ارتباط بی‌دلیل قطع می‌شد).", "A Wi-Fi network is required."))
    c.d["wpsk"] = ""
    d = api_ok("POST", "/api/check_update", body={"ssid": ssid, "psk": psk})
    return {"text": L("✅ %s\nچند دقیقه‌ی دیگر دوباره به دستگاه وصل شو.", "✅ %s\nReconnect in a few minutes.") %
            ((fa_text(d.get("msg", "")) or d.get("msg", "")) if getattr(_tl, "lang", "fa") == "fa" else d.get("msg", "")),
            "log": "update"}


@skill("help.about", "system", ("راهنمای دستیار", "About the assistant"),
       ("دستیار چه کارهایی می‌کند و چه چیزهایی فقط با دکمه‌ی فیزیکی است", "What I can do, and what needs the physical button"),
       icon="❓", kw=[(_rx(["راهنما", "کمک", "چه کاری", "چی کار", "help", "what can you", "about"]),)])
def _run_help(c):
    lines = [L("❓ من دستیار شخصی Byte Box هستم:", "❓ I'm the Byte Box personal assistant:"),
             L("• هر کاری که از منو یا با نوشتن بخواهی را مرحله‌به‌مرحله می‌پرسم و انجام می‌دهم.", "• I ask for details step by step and do what you pick."),
             L("• هر تغییری قبل از اجرا خلاصه و تایید می‌گیرد؛ کارهای حساس هشدار قرمز دارند.", "• Every change shows a summary and needs your confirmation."),
             L("• دقیقا در محدوده‌ی دسترسی‌های خودت کار می‌کنم؛ چیزی که اجازه‌اش را نداری انجام نمی‌دهم.", "• I only act within your own permissions."),
             L("• می‌توانی هر زمان بنویسی «لغو»، «برگشت» یا «منو».", "• Type “cancel”, “back” or “menu” any time.")]
    if c.is_admin:
        lines.append(L("• خاموش کردن دستگاه (نگه‌داشتن دکمه ۱ ثانیه) و بازنشانی هات‌اسپات/رمز مدیر (۵ بار فشار پشت‌سرهم) فقط با دکمه‌ی فیزیکی روی دستگاه ممکن است و از طریق دستیار انجام نمی‌شود.",
                       "• Powering off (hold the button 1s) and resetting the hotspot/admin login (5 quick presses) are physical-button-only."))
    return {"text": "\n".join(lines), "kind": "info"}


# ============================================================================
# FLASK INTEGRATION
# ============================================================================
def _who(ident):
    """Opaque id of THIS login session of THIS user. It changes on every login/logout, so the browser
    can tell that the chat history it stored belongs to somebody else and throw it away."""
    sid = session.get("ai_sid")
    if not sid:
        sid = session["ai_sid"] = secrets.token_hex(8)
    raw = "%s:%s:%s" % (_owner_key(ident), sid, _APP.secret_key)
    return hashlib.sha256(raw.encode("utf-8", "ignore")).hexdigest()[:16]


def _owner_hash(ident):
    """Opaque id of the USER only (stable across logins). Used to spot a page that belongs to another user."""
    raw = "%s:%s" % (_owner_key(ident), _APP.secret_key)
    return hashlib.sha256(raw.encode("utf-8", "ignore")).hexdigest()[:16]


def init_assistant(app, ns):
    """Call once from the main program:  assistant.init_assistant(app, globals())"""
    global _APP, _NS
    _APP, _NS = app, ns

    @app.route("/api/assistant/message", methods=["POST"])
    def _assistant_message():
        # custom header => browsers must pre-flight cross-site calls (CSRF defence in depth)
        if request.headers.get("X-Assistant") != "1":
            return jsonify({"ok": False, "msg": "Forbidden"}), 403
        ident = identity()
        if not ident:
            return jsonify({"ok": False, "msg": "Unauthorized. Please log in."}), 401
        if (request.content_length or 0) > 20000:
            return jsonify({"ok": False, "msg": "Request too large"}), 413
        if not _rate_ok(_owner_key(ident)):
            return jsonify({"ok": False, "msg": "Too many messages, slow down."}), 429
        req = request.get_json(silent=True)
        if not isinstance(req, dict):
            return jsonify({"ok": False, "msg": "Bad request"}), 400
        _tl.lang = "fa" if req.get("lang") == "fa" else "en"
        try:
            res = process(req, ident)
        except Exception as e:  # never leak a traceback to the browser
            print("[ASSISTANT] error:", repr(e))
            res = {"ok": True, "cid": req.get("cid"), "actions": [], "input": None,
                   "messages": [M(L("❌ مشکلی پیش آمد. «منو» را بزن و دوباره امتحان کن.", "❌ Something went wrong. Open the menu and try again."), "error")]}
        res["owner"] = _owner_hash(ident)
        resp = jsonify(res)
        resp.headers["Cache-Control"] = "no-store"
        return resp

    @app.route("/assistant/widget.js")
    def _assistant_widget():
        resp = Response(WIDGET_JS.replace("__VER__", ASSISTANT_VERSION), mimetype="application/javascript")
        resp.headers["Cache-Control"] = "no-cache"
        return resp

    @app.route("/assistant/font.woff2")
    def _assistant_font():
        # Vazirmatn (SIL OFL 1.1) - subset to Persian + Latin, embedded so it works offline on the Pi
        import base64
        resp = Response(base64.b64decode("".join(FONT_B64.split())), mimetype="font/woff2")
        resp.headers["Cache-Control"] = "public, max-age=31536000, immutable"
        return resp

    @app.after_request
    def _assistant_inject(resp):
        """Add the Ask AI tab to the main page (only for logged-in users)."""
        try:
            if (request.path == "/" and request.method == "GET" and resp.status_code == 200
                    and resp.mimetype == "text/html" and not resp.direct_passthrough):
                body = resp.get_data(as_text=True)
                ident = identity() if ('id="settingsModal"' in body and "</body>" in body) else None
                if ident:
                    tag = '<script src="/assistant/widget.js?v=%s" data-who="%s" data-owner="%s" defer></script>' % (ASSISTANT_VERSION, _who(ident), _owner_hash(ident))
                    i = body.rfind("</body>")
                    resp.set_data(body[:i] + tag + body[i:])
        except Exception as e:
            print("[ASSISTANT] inject failed:", repr(e))
        return resp

    print("[ASSISTANT] personal assistant ready (v%s, %d skills)" % (ASSISTANT_VERSION, len(SKILLS)))


WIDGET_JS = r"""(function () {
  if (window.__aiAsk) return; window.__aiAsk = true;
  var SELF = document.currentScript || document.querySelector('script[src*="assistant/widget.js"]');
  var WHO = (SELF && SELF.getAttribute('data-who')) || '';
  var OWNER = (SELF && SELF.getAttribute('data-owner')) || '';
  var LS = window.localStorage, SS = window.sessionStorage;

  /* ------------------------------------------------------------------ i18n */
  function lang() {
    /* the main program keeps its language in the global `currentLang` (see applyLanguage) */
    try { if (typeof currentLang !== 'undefined') return currentLang === 'fa' ? 'fa' : 'en'; } catch (e) {}
    try { return LS.getItem('ui-lang') === 'fa' ? 'fa' : 'en'; } catch (e) { return 'en'; }
  }
  var STR = {
    fa: { tab: 'دستیار هوشمند', brand: 'دستیار هوشمند', sub: 'هر کاری داری بگو، من انجامش می‌دم', ph: 'بنویس چه کاری می‌خواهی…', pwph: 'رمز را بنویس…',
      newchat: 'گفتگوی جدید', search: 'جستجوی کار…', back: 'برگشت', cancel: 'لغو', yes: 'تایید و انجام بده', no: 'لغو',
      skip: 'رد کردن', next: 'ادامه', menu: 'منوی اصلی', tryit: 'مثلاً:', err: 'ارتباط با دستگاه برقرار نشد.',
      copy: 'کپی', copied: 'کپی شد ✓', drop: 'فایل‌ها را اینجا رها کن یا برای انتخاب بزن', exists: 'از قبل وجود دارد؛ رد شد',
      done: 'انجام شد', failed: 'ناموفق', useDef: 'استفاده از «%s»', none: 'موردی پیدا نشد', items: 'مورد',
      hint: 'یکی از کارها را از فهرست کناری انتخاب کن، یا همین‌جا بنویس.' },
    en: { tab: 'Ask AI', brand: 'Ask AI', sub: "Tell me what you need and I'll do it", ph: 'Type what you need…', pwph: 'Type the password…',
      newchat: 'New chat', search: 'Search tasks…', back: 'Back', cancel: 'Cancel', yes: 'Confirm & do it', no: 'Cancel',
      skip: 'Skip', next: 'Continue', menu: 'Main menu', tryit: 'e.g.', err: 'Could not reach the device.',
      copy: 'Copy', copied: 'Copied ✓', drop: 'Drop files here or tap to choose', exists: 'already exists; skipped',
      done: 'done', failed: 'failed', useDef: 'Use “%s”', none: 'Nothing found', items: 'item(s)',
      hint: 'Pick a task from the list on the side, or just type here.' }
  };
  function T(k) { return STR[lang()][k]; }
  var EXAMPLES = {
    fa: { admin: ['یه عضو جدید بساز', 'فایل‌ها را نشان بده', 'وضعیت پروژه‌ها', 'گزارش فعالیت‌ها'],
          client: ['فایل‌هایم را نشان بده', 'کارهای من', 'دسترسی‌های من', 'آپلود فایل'] },
    en: { admin: ['Create a new member', 'Show my files', 'Projects overview', 'Activity log'],
          client: ['Show my files', 'My tasks', 'What can I do?', 'Upload a file'] }
  };
  function isMobile() { try { return window.matchMedia ? window.matchMedia('(max-width: 900px)').matches : false; } catch (e) { return false; } }

  /* ------------------------------------------------------------------ CSS */
  var css = document.createElement('style');
  css.textContent = [
    "@font-face{font-family:'Vazirmatn';src:url('/assistant/font.woff2?v=__VER__') format('woff2');font-weight:100 900;font-display:swap}",
    '.aiv{--f:"Vazirmatn","Inter","Segoe UI",Tahoma,system-ui,sans-serif;display:grid;grid-template-columns:290px 1fr;gap:16px;',
    'height:calc(100vh - 215px);height:calc(100dvh - 215px);min-height:520px;max-height:960px;font-family:var(--f);font-size:15.5px;line-height:1.8}',
    '.aiv *{box-sizing:border-box;font-family:inherit}.aiv button{-webkit-tap-highlight-color:transparent}',
    '.aiv-side,.aiv-main{background:var(--panel);border:1px solid var(--border-light);border-radius:var(--radius);box-shadow:var(--card-shadow);min-height:0}',
    '.aiv-side{display:flex;flex-direction:column;overflow:hidden}',
    '.aiv-brand{display:flex;align-items:center;gap:12px;padding:16px 16px 12px}',
    '.aiv-logo{width:40px;height:40px;border-radius:13px;display:grid;place-items:center;font-size:21px;color:#fff;flex:none;background:linear-gradient(135deg,var(--accent),#8b5cf6)}',
    '.aiv-brand b{display:block;font-size:17px;font-weight:800;color:var(--muted);line-height:1.35}.aiv-brand small{display:block;color:var(--muted-2);font-size:12.5px;line-height:1.5}',
    '.aiv-find{padding:0 14px 8px}.aiv-find input{width:100%;padding:9px 13px;border-radius:12px;border:1px solid var(--border-light);background:var(--input-bg);color:var(--muted);font-size:14.5px;outline:none}',
    '.aiv-find input:focus,.aiv-comp textarea:focus,.aiv-comp input:focus{border-color:var(--accent);box-shadow:0 0 0 3px rgba(59,130,246,.16)}',
    '.aiv-list{flex:1;overflow-y:auto;padding:2px 10px 12px}',
    '.aiv-g{border-radius:14px;margin:4px 0}.aiv-gh{display:flex;align-items:center;gap:10px;width:100%;padding:11px 12px;border:0;border-radius:14px;background:transparent;color:var(--muted);cursor:pointer;font-size:15px;font-weight:800;text-align:start}',
    '.aiv-gh:hover{background:var(--surface-alt)}.aiv-gh .c{margin-inline-start:auto;font-size:12px;color:var(--muted-2);font-weight:600;background:var(--surface-alt);border-radius:999px;padding:0 8px}',
    '.aiv-gh .v{font-size:11px;color:var(--muted-2);transition:transform .2s}.aiv-g.open .aiv-gh .v{transform:rotate(180deg)}',
    '.aiv-gb{display:none;padding:2px 4px 8px}.aiv-g.open .aiv-gb{display:block}',
    '.aiv-sk{display:flex;align-items:flex-start;gap:10px;width:100%;text-align:start;padding:9px 10px;margin:1px 0;border:0;border-radius:12px;background:transparent;color:var(--muted);cursor:pointer;transition:background .15s}',
    '.aiv-sk:hover{background:var(--surface-alt)}.aiv-sk .i{width:30px;height:30px;border-radius:9px;background:var(--surface-alt);display:grid;place-items:center;flex:none;font-size:16px}',
    '.aiv-sk .t{display:block;font-size:14.5px;font-weight:700;line-height:1.5}.aiv-sk .d{display:block;font-size:12.5px;color:var(--muted-2);line-height:1.55;font-weight:400}',
    '.aiv-sk.off{opacity:.5}',
    '.aiv-main{display:flex;flex-direction:column;overflow:hidden}',
    '.aiv-top{display:flex;align-items:center;gap:10px;padding:10px 12px;border-bottom:1px solid var(--border-light)}',
    '.aiv-top .aiv-logo{width:34px;height:34px;font-size:18px;border-radius:11px}.aiv-top b{font-size:16px;font-weight:800;color:var(--muted)}.aiv-top .sp{flex:1}',
    '.aiv-top .aiv-logo,.aiv-top b{display:none}',
    '.aiv-ic{height:36px;padding:0 14px;border-radius:12px;border:1px solid var(--border-light);background:var(--surface-alt);color:var(--muted);font-size:14px;font-weight:600;cursor:pointer;display:inline-flex;align-items:center;gap:6px}',
    '.aiv-ic:hover{border-color:var(--accent);color:var(--accent)}',
    '.aiv-task{display:none;align-items:center;gap:8px;padding:8px 14px;background:rgba(59,130,246,.08);border-bottom:1px solid var(--border-light)}',
    '.aiv-task.on{display:flex}.aiv-task .tt{flex:1;min-width:0;font-weight:800;color:var(--accent);font-size:14.5px;overflow:hidden;text-overflow:ellipsis;white-space:nowrap}',
    '.aiv-pill{flex:none;border:1px solid var(--border-light);background:var(--panel);color:var(--muted);border-radius:999px;padding:5px 13px;font-size:13.5px;font-weight:600;cursor:pointer;display:inline-flex;align-items:center;gap:5px;white-space:nowrap}',
    '.aiv-pill:hover{border-color:var(--accent);color:var(--accent)}.aiv-pill.warn:hover{border-color:#ef4444;color:#ef4444}',
    '.aiv-scroll{flex:1;overflow-y:auto;padding:20px 20px 6px;-webkit-overflow-scrolling:touch}',
    '.aiv-stream{display:flex;flex-direction:column;gap:12px;max-width:820px;margin:0 auto}',
    '.aiv-row{display:flex;gap:9px;align-items:flex-start;animation:aivIn .2s ease}.aiv-row.me{flex-direction:row-reverse}',
    '.aiv-av{width:30px;height:30px;border-radius:10px;display:grid;place-items:center;font-size:15px;flex:none;color:#fff;background:linear-gradient(135deg,var(--accent),#8b5cf6)}',
    '.aiv-b{position:relative;max-width:min(640px,86%);padding:10px 15px;border-radius:18px;white-space:pre-wrap;word-break:break-word;unicode-bidi:plaintext;border:1px solid var(--border-light);background:var(--surface-alt);color:var(--muted)}',
    '.aiv-row.bot .aiv-b{border-start-start-radius:5px}.aiv-row.me .aiv-b{background:var(--accent);border-color:var(--accent);color:#fff;border-end-end-radius:5px}',
    '.aiv-b.error{border-color:#ef4444;background:rgba(239,68,68,.09)}.aiv-b.success{border-color:#10b981;background:rgba(16,185,129,.1)}',
    '.aiv-b.warn{border-color:#f59e0b;background:rgba(245,158,11,.12);font-weight:600}.aiv-b.prompt{font-weight:600;background:var(--panel)}',
    '.aiv-cp{display:block;margin-top:6px;border:1px solid var(--border-light);background:var(--panel);color:var(--muted);cursor:pointer;font-size:12.5px;padding:3px 10px;border-radius:999px}',
    '.aiv-sum{width:100%;max-width:640px;border:1.5px dashed var(--accent);border-radius:16px;background:rgba(59,130,246,.06);padding:10px 15px}',
    '.aiv-sum .h{font-weight:800;color:var(--accent);margin-bottom:4px;font-size:14.5px}.aiv-sum .l{padding:4px 0;border-top:1px solid var(--border-light);unicode-bidi:plaintext;white-space:pre-wrap;word-break:break-word}',
    '.aiv-dots{display:inline-flex;gap:5px;padding:6px 2px}.aiv-dots i{width:7px;height:7px;border-radius:50%;background:var(--muted-2);animation:aivD 1.1s infinite ease-in-out}',
    '.aiv-dots i:nth-child(2){animation-delay:.15s}.aiv-dots i:nth-child(3){animation-delay:.3s}',
    '@keyframes aivD{0%,80%,100%{transform:scale(.55);opacity:.4}40%{transform:scale(1);opacity:1}}@keyframes aivIn{from{opacity:0;transform:translateY(5px)}to{opacity:1;transform:none}}',
    '.aiv-pr{margin:0 0 4px;padding-inline-start:39px;max-width:720px}.aiv-hint{color:var(--muted-2);font-size:14px}',
    '.aiv-menu{border:1px solid var(--border-light);border-radius:16px;padding:4px 6px;background:var(--panel)}',
    '.aiv-opts{display:flex;flex-direction:column;gap:7px}.aiv-nav{display:flex;flex-wrap:wrap;gap:7px;margin-bottom:8px}',
    '.aiv-o{display:flex;align-items:center;gap:11px;width:100%;text-align:start;padding:11px 14px;border-radius:14px;border:1.5px solid var(--border-light);background:var(--panel);color:var(--muted);cursor:pointer;font-size:15px;font-weight:600;transition:border-color .15s;unicode-bidi:plaintext}',
    '.aiv-o:hover:not(:disabled){border-color:var(--accent)}.aiv-o:disabled{opacity:.45;cursor:not-allowed}',
    '.aiv-o .h{margin-inline-start:auto;font-size:12.5px;color:var(--muted-2);font-weight:500;white-space:nowrap}',
    '.aiv-o.sel{border-color:var(--accent);background:rgba(59,130,246,.1)}',
    '.aiv-o .ck{width:21px;height:21px;border-radius:7px;border:2px solid var(--switch-off);display:grid;place-items:center;flex:none;font-size:12px;color:#fff}.aiv-o.sel .ck{background:var(--accent);border-color:var(--accent)}',
    '.aiv-o.primary{background:var(--accent);border-color:var(--accent);color:#fff}.aiv-o.danger{background:#dc2626;border-color:#dc2626;color:#fff}.aiv-o.cmd{border-style:dashed}',
    '.aiv-o.navb{width:auto;padding:6px 13px;border-radius:999px;font-size:13.5px}',
    '.aiv-orow{display:flex;gap:7px}.aiv-orow .aiv-o:first-child{flex:1;min-width:0}.aiv-alt{width:auto!important;padding:8px 14px!important;flex:none}',
    '.aiv-big{display:flex;gap:8px;flex-wrap:wrap;margin-top:8px}.aiv-big .aiv-o{width:auto;flex:1;min-width:130px;justify-content:center;padding:12px 16px}',
    '.aiv-chips{display:flex;gap:8px;align-items:center;max-width:820px;margin:0 auto;padding:6px 20px 0;overflow-x:auto;scrollbar-width:none;width:100%}',
    '.aiv-chips::-webkit-scrollbar{display:none}.aiv-chips small{color:var(--muted-2);font-size:12.5px;flex:none}',
    '.aiv-comp{display:flex;gap:9px;align-items:flex-end;padding:10px 16px 14px;max-width:860px;width:100%;margin:0 auto}',
    '.aiv-comp textarea,.aiv-comp input{flex:1;resize:none;padding:11px 15px;border-radius:16px;border:1.5px solid var(--border-light);background:var(--input-bg);color:var(--muted);font-size:16px;line-height:1.65;outline:none;max-height:140px;min-width:0}',
    '.aiv-send{width:48px;height:48px;border-radius:16px;border:0;background:var(--accent);color:#fff;font-size:19px;cursor:pointer;flex:none}.aiv-send:disabled{opacity:.5}',
    '.aiv-drop{display:block;border:2px dashed var(--accent);border-radius:16px;padding:22px 14px;text-align:center;background:rgba(59,130,246,.06);cursor:pointer;font-weight:700;color:var(--accent)}',
    '.aiv-drop.over{background:rgba(59,130,246,.18)}.aiv-drop .i{font-size:30px;display:block}',
    '.aiv-up{display:flex;flex-direction:column;gap:7px;margin-top:8px}.aiv-uf{padding:9px 13px;border-radius:13px;border:1px solid var(--border-light);background:var(--panel);font-size:14px;unicode-bidi:plaintext}',
    '.aiv-uf .n{display:flex;gap:8px;justify-content:space-between;font-weight:600}.aiv-uf .n span{overflow:hidden;text-overflow:ellipsis;white-space:nowrap}.aiv-uf .n em{font-style:normal;color:var(--muted-2);font-size:12.5px;flex:none}',
    '.aiv-pg{height:6px;border-radius:6px;background:var(--surface-alt-2);margin-top:6px;overflow:hidden}.aiv-pg>div{height:100%;width:0;background:linear-gradient(90deg,var(--accent),#8b5cf6);transition:width .15s}',
    /* mobile: one column, no sidebar, compact */
    '@media(max-width:900px){.aiv{grid-template-columns:1fr;gap:0;height:calc(100vh - 185px);height:calc(100dvh - 185px);min-height:430px;font-size:15px}',
    '.aiv-side{display:none}.aiv-top .aiv-logo,.aiv-top b{display:grid}.aiv-top b{display:block}.aiv-scroll{padding:14px 12px 4px}.aiv-av{display:none}.aiv-b{max-width:94%;font-size:15px}',
    '.aiv-pr{padding-inline-start:0}.aiv-chips{padding:6px 12px 0}.aiv-comp{padding:8px 10px 12px}.aiv-o{padding:10px 12px;font-size:14.5px}.aiv-big .aiv-o{min-width:0}}'
  ].join('');
  document.head.appendChild(css);

  /* ------------------------------------------------------------------ DOM */
  var bar = document.getElementById('viewTabs');
  if (!bar) return;
  var tab = document.createElement('button');
  tab.className = 'view-tab'; tab.id = 'viewTabAi'; tab.setAttribute('data-view', 'ai');
  tab.innerHTML = '<span>✨</span><span data-i18n="tab_ask_ai" id="aiTabLabel"></span>';
  try { if (typeof TRANSLATIONS !== 'undefined') { TRANSLATIONS.fa.tab_ask_ai = STR.fa.tab; TRANSLATIONS.en.tab_ask_ai = STR.en.tab; } } catch (e) {}
  tab.querySelector('#aiTabLabel').textContent = STR[lang()].tab;
  bar.appendChild(tab); bar.style.display = '';

  var view = document.createElement('div'); view.id = 'aiView'; view.style.display = 'none';
  view.innerHTML =
    '<div class="aiv"><aside class="aiv-side"><div class="aiv-brand"><div class="aiv-logo">✨</div><div><b data-k="brand"></b><small data-k="sub"></small></div></div>' +
    '<div class="aiv-find"><input type="search" data-k="search" autocomplete="off"></div><div class="aiv-list"></div></aside>' +
    '<section class="aiv-main"><div class="aiv-top"><div class="aiv-logo">✨</div><b data-k="brand"></b><div class="sp"></div><button class="aiv-ic" data-a="new" type="button"><span>＋</span><span data-k="newchat"></span></button></div>' +
    '<div class="aiv-task"><div class="tt"></div><button class="aiv-pill" data-a="back" type="button"></button><button class="aiv-pill warn" data-a="cancel" type="button"></button></div>' +
    '<div class="aiv-scroll"><div class="aiv-stream"></div></div><div class="aiv-chips"></div>' +
    '<div class="aiv-comp"><textarea rows="1"></textarea><input type="password" style="display:none" autocomplete="new-password"><button class="aiv-send" type="button">➤</button></div></section></div>';
  var host = document.getElementById('myTasksView') || document.getElementById('tmView') || document.getElementById('filesView');
  host.parentNode.insertBefore(view, host.nextSibling);

  var $root = view.querySelector('.aiv'), $list = view.querySelector('.aiv-list'), $find = view.querySelector('.aiv-find input'),
      $stream = view.querySelector('.aiv-stream'), $scroll = view.querySelector('.aiv-scroll'), $chips = view.querySelector('.aiv-chips'),
      $ta = view.querySelector('textarea'), $pw = view.querySelector('.aiv-comp input'), $send = view.querySelector('.aiv-send'),
      $task = view.querySelector('.aiv-task'), $tt = view.querySelector('.aiv-task .tt'), $back = view.querySelector('[data-a=back]'),
      $cancel = view.querySelector('[data-a=cancel]'), $new = view.querySelector('[data-a=new]');
  function el(tag, cls, txt) { var e = document.createElement(tag); if (cls) e.className = cls; if (txt != null) e.textContent = txt; return e; }

  /* ----------------------------------------------------------------- state */
  /* The stored chat belongs to ONE login session. A different user / a new login => start clean. */
  try {
    if (WHO && SS.getItem('ai-who') !== WHO) {
      ['ai-cid', 'ai-hist3', 'ai-hist-lang', 'ai-hist2'].forEach(function (k) { SS.removeItem(k); });
      SS.setItem('ai-who', WHO);
    }
  } catch (e) {}
  var cid = SS.getItem('ai-cid'); if (!cid) { cid = Math.random().toString(36).slice(2) + Date.now().toString(36); SS.setItem('ai-cid', cid); }
  var hist = []; try { hist = JSON.parse(SS.getItem('ai-hist3') || '[]'); } catch (e) {}
  var histLang = SS.getItem('ai-hist-lang') || '';
  var busy = false, started = false, lastInput = null, menuData = null, promptEl = null, task = '', typingEl = null, curLang = lang();
  var FOLD = {}; try { FOLD = JSON.parse(LS.getItem('ai-fold') || '{}'); } catch (e) {}
  function saveHist() { try { SS.setItem('ai-hist3', JSON.stringify(hist.slice(-120))); SS.setItem('ai-hist-lang', curLang); } catch (e) {} }
  function isAdmin() { return !!window.SERVER_IS_ADMIN; }

  function relabel() {
    $root.dir = curLang === 'fa' ? 'rtl' : 'ltr';
    view.querySelectorAll('[data-k]').forEach(function (n) {
      var k = n.getAttribute('data-k'); if (k === 'search') n.placeholder = T('search'); else n.textContent = T(k);
    });
    $back.textContent = '↩ ' + T('back'); $cancel.textContent = '✖ ' + T('cancel');
    var tl = document.getElementById('aiTabLabel'); if (tl) tl.textContent = T('tab');
    setComposer(lastInput); renderSide(); renderChips();
  }

  /* ---------------------------------------------- foldable group list (shared) */
  function accordion(groups, onPick, query, defOpen) {
    var wrap = document.createDocumentFragment(), q = (query || '').trim().toLowerCase();
    groups.forEach(function (g, gi) {
      var items = g.items.filter(function (it) { return !q || (it.title + ' ' + it.desc).toLowerCase().indexOf(q) >= 0; });
      if (!items.length) return;
      var open = q ? true : (FOLD[g.id] !== undefined ? !!FOLD[g.id] : (defOpen && gi === 0));
      var box = el('div', 'aiv-g' + (open ? ' open' : ''));
      var h = el('button', 'aiv-gh'); h.type = 'button';
      h.appendChild(el('span', null, g.icon)); h.appendChild(el('span', null, g.title)); h.appendChild(el('span', 'c', String(items.length))); h.appendChild(el('span', 'v', '▼'));
      h.onclick = function () { var o = !box.classList.contains('open'); box.classList.toggle('open', o); FOLD[g.id] = o; try { LS.setItem('ai-fold', JSON.stringify(FOLD)); } catch (e) {} };
      var body = el('div', 'aiv-gb');
      items.forEach(function (it) {
        var b = el('button', 'aiv-sk' + (it.enabled ? '' : ' off')); b.type = 'button'; b.title = it.enabled ? it.desc : it.reason;
        b.appendChild(el('span', 'i', it.enabled ? it.icon : '🔒'));
        var tx = el('span'); tx.appendChild(el('span', 't', it.title)); tx.appendChild(el('span', 'd', it.enabled ? it.desc : it.reason)); b.appendChild(tx);
        b.onclick = function () { onPick(it); }; body.appendChild(b);
      });
      box.appendChild(h); box.appendChild(body); wrap.appendChild(box);
    });
    return wrap;
  }
  function renderSide() {
    $list.innerHTML = '';
    if (!menuData) return;
    var f = accordion(menuData.groups, pickSkill, $find.value, true);
    if (!f.childNodes.length) $list.appendChild(el('div', 'aiv-hint', T('none'))); else $list.appendChild(f);
  }
  $find.addEventListener('input', renderSide);
  function pickSkill(it) {
    if (!it.enabled) { addBot('🚫 ' + it.title + '\n' + it.reason, 'error'); clearPrompt(); return; }
    send('skill', it.id, null, it.title);
  }

  /* -------------------------------------------------------------- messages */
  function scrollDown() { setTimeout(function () { $scroll.scrollTop = $scroll.scrollHeight; }, 30); }
  function copyText(t, btn) {
    function ok() { var o = btn.textContent; btn.textContent = T('copied'); setTimeout(function () { btn.textContent = o; }, 1200); }
    try { if (navigator.clipboard && window.isSecureContext) { navigator.clipboard.writeText(t).then(ok); return; } } catch (e) {}
    var x = document.createElement('textarea'); x.value = t; x.style.position = 'fixed'; x.style.opacity = '0'; document.body.appendChild(x); x.select();
    try { document.execCommand('copy'); ok(); } catch (e) {} x.remove();
  }
  function addMsg(role, text, kind, save) {
    var node;
    if (role === 'bot' && kind === 'title') {
      task = text; return null;                       /* shown in the task bar instead of the stream */
    } else if (role === 'bot' && kind === 'summary') {
      var lines = String(text).split('\n'); node = el('div', 'aiv-sum'); node.appendChild(el('div', 'h', lines[0]));
      lines.slice(1).forEach(function (l) { if (l.trim()) node.appendChild(el('div', 'l', l)); });
    } else {
      node = el('div', 'aiv-row ' + role);
      if (role === 'bot') node.appendChild(el('div', 'aiv-av', '✨'));
      var b = el('div', 'aiv-b' + (kind ? ' ' + kind : ''), text); node.appendChild(b);
      var m = role === 'bot' ? String(text).match(/🔑[^:：\n]*[:：]\s*(\S+)/) : null;   /* copy button only when a password is shown */
      if (m) { var c = el('button', 'aiv-cp', '⧉ ' + T('copy')); c.type = 'button'; c.onclick = function () { copyText(m[1], c); }; b.appendChild(c); }
    }
    if (promptEl && promptEl.parentNode) $stream.insertBefore(node, promptEl); else $stream.appendChild(node);
    if (save !== false) { hist.push({ r: role, t: text, k: kind || '' }); saveHist(); }
    scrollDown(); return node;
  }
  function addBot(t, k) { return addMsg('bot', t, k); }
  function clearPrompt() { if (promptEl) { promptEl.remove(); promptEl = null; } }
  function showTyping(on) {
    if (on) { clearPrompt(); typingEl = el('div', 'aiv-row bot'); typingEl.appendChild(el('div', 'aiv-av', '✨'));
      var b = el('div', 'aiv-b'); var d = el('span', 'aiv-dots'); d.innerHTML = '<i></i><i></i><i></i>'; b.appendChild(d); typingEl.appendChild(b); $stream.appendChild(typingEl); scrollDown(); }
    else if (typingEl) { typingEl.remove(); typingEl = null; }
  }

  /* --------------------------------------------------------------- network */
  async function send(type, value, extra, echo) {
    if (busy) return; busy = true; $send.disabled = true;
    if (echo) addMsg('me', echo);
    showTyping(true);
    try {
      var body = Object.assign({ cid: cid, lang: lang(), type: type, value: value }, extra || {});
      var r = await fetch('/api/assistant/message', { method: 'POST', headers: { 'Content-Type': 'application/json', 'X-Assistant': '1' }, body: JSON.stringify(body) });
      var j = await r.json().catch(function () { return null; });
      showTyping(false);
      if (!r.ok || !j) addBot((j && j.msg) || T('err'), 'error'); else handle(j);
    } catch (e) { showTyping(false); addBot(T('err'), 'error'); }
    busy = false; $send.disabled = false;
  }
  function handle(j) {
    if (j.owner && OWNER && j.owner !== OWNER) {                      /* someone else logged in from another tab: this page is stale */
      var lastRl = +SS.getItem('ai-rl') || 0;
      if (Date.now() - lastRl > 15000) {                      /* at most one automatic refresh per 15 s (no reload loops) */
        try { SS.setItem('ai-rl', String(Date.now())); ['ai-cid', 'ai-hist3', 'ai-hist-lang', 'ai-who'].forEach(function (k) { SS.removeItem(k); }); } catch (e) {}
        location.reload(); return;
      }
    }
    if (j.cid && j.cid !== cid) { cid = j.cid; SS.setItem('ai-cid', cid); }
    if (j.catalog) { menuData = j.catalog; renderSide(); }
    (j.messages || []).forEach(function (m) { addMsg('bot', m.text, m.kind); });
    lastInput = j.input;
    if (!j.input || j.input.kind === 'menu') task = '';
    var g0 = j.input && j.input.kind === 'menu' && j.input.groups && j.input.groups[0];
    if (g0 && g0.id !== 'x' && !j.input.compact) { menuData = j.input; renderSide(); }
    renderPrompt(j.input); setComposer(j.input); renderTask(j.input); renderChips();
    (j.actions || []).forEach(runAction);
  }

  /* ------------------------------------------------------- task bar / chips */
  function renderTask(inp) {
    $tt.textContent = task || ''; $task.classList.toggle('on', !!task);
    $back.style.display = (inp && inp.can_back) ? '' : 'none';
  }
  $back.onclick = function () { send('back', null, null, '↩ ' + T('back')); };
  $cancel.onclick = function () { send('cancel', null, null, '✖ ' + T('cancel')); };
  $new.onclick = newChat;
  function newChat() { hist = []; saveHist(); $stream.innerHTML = ''; promptEl = null; task = ''; send('start', null); }
  function renderChips() {
    $chips.innerHTML = '';
    if (task) return;
    $chips.appendChild(el('small', null, T('tryit')));
    EXAMPLES[curLang][isAdmin() ? 'admin' : 'client'].forEach(function (t) {
      var b = el('button', 'aiv-pill', t); b.type = 'button'; b.onclick = function () { send('text', t, null, t); }; $chips.appendChild(b);
    });
  }

  /* ----------------------------------------------------------- the prompt */
  function opt(o, onPick, multi, state) {
    var b = el('button', 'aiv-o' + (o.kind === 'primary' ? ' primary' : '') + (o.kind === 'cmd' ? ' cmd' : '') + (o.kind === 'nav' ? ' navb' : ''));
    b.type = 'button'; if (o.disabled) b.disabled = true;
    function paint() {
      b.textContent = ''; var on = multi ? state[o.value] : !!o.selected;
      if (multi) b.appendChild(el('span', 'ck', on ? '✓' : ''));
      b.appendChild(el('span', null, (!multi && o.selected ? '☑ ' : '') + o.label));
      if (o.hint) b.appendChild(el('span', 'h', o.hint));
      b.classList.toggle('sel', !!on && (multi || o.kind !== 'primary'));
    }
    paint();
    b.onclick = function () { if (multi) { state[o.value] = !state[o.value]; paint(); } else onPick(o); };
    return b;
  }
  function renderPrompt(inp) {
    clearPrompt();
    if (!inp) return;
    var k = inp.kind, box = el('div', 'aiv-pr');
    if (k === 'menu') {
      var g0 = inp.groups && inp.groups[0];
      if (g0 && g0.id === 'x') {                                  /* "which one do you mean?" */
        var l0 = el('div', 'aiv-opts');
        g0.items.forEach(function (it) { var o = el('button', 'aiv-o'); o.type = 'button'; o.appendChild(el('span', null, it.icon + ' ' + it.title)); o.onclick = function () { pickSkill(it); }; l0.appendChild(o); });
        box.appendChild(l0);
      } else if (inp.compact) {
        var cr = el('div', 'aiv-big'); var mb = el('button', 'aiv-o', '🏠 ' + T('menu')); mb.type = 'button'; mb.style.flex = 'none';
        mb.onclick = function () { send('menu', null, null, T('menu')); }; cr.appendChild(mb); box.appendChild(cr);
      } else if (isMobile()) {                                    /* mobile: foldable list inside the chat */
        var m = el('div', 'aiv-menu'); m.appendChild(accordion(inp.groups || [], pickSkill, '', false)); box.appendChild(m);
      } else { box.appendChild(el('div', 'aiv-hint', T('hint'))); }
    } else if (k === 'confirm') {
      var bg = el('div', 'aiv-big');
      var y = el('button', 'aiv-o ' + (inp.risk === 'high' ? 'danger' : 'primary'), (inp.risk === 'high' ? '⚠️ ' : '✅ ') + T('yes')); y.type = 'button';
      y.onclick = function () { send('confirm', 'yes', { token: inp.token }, T('yes')); };
      var n = el('button', 'aiv-o', '✖ ' + T('no')); n.type = 'button'; n.onclick = function () { send('confirm', 'no', { token: inp.token }, T('no')); };
      bg.appendChild(y); bg.appendChild(n); box.appendChild(bg);
    } else if (k === 'choice' || k === 'yesno' || k === 'multi') {
      var multi = !!inp.multiple, state = {}, list = el('div', 'aiv-opts'), navs = el('div', 'aiv-nav');
      (inp.options || []).forEach(function (o) { if (multi) state[o.value] = !!o.selected; });
      (inp.options || []).forEach(function (o) {
        var node;
        if (o.kind === 'nav') { navs.appendChild(opt(o, function (x) { send('choice', x.value, null, null); }, false)); return; }
        if (o.alt) {
          node = el('div', 'aiv-orow'); node.appendChild(opt(o, function (x) { send('choice', x.value, null, null); }, false));
          var a = el('button', 'aiv-o aiv-alt', o.alt.label); a.type = 'button'; a.onclick = function () { send('choice', o.alt.value, null, null); }; node.appendChild(a);
        } else if (inp.browse) {
          node = opt(o, function (x) { send('choice', x.value, null, (x.kind === 'dir' || x.kind === 'primary' || x.kind === 'cmd') ? null : x.label); }, false);
        } else {
          node = opt(o, function (x) { send('choice', x.value, null, x.label.replace(/^[^\w\u0600-\u06FF«"]+/, '')); }, multi, state);
        }
        list.appendChild(node);
      });
      if (navs.children.length) box.appendChild(navs);
      box.appendChild(list);
      var tail = el('div', 'aiv-big');
      if (multi) { var nx = el('button', 'aiv-o primary', '✔ ' + T('next')); nx.type = 'button';
        nx.onclick = function () { var v = Object.keys(state).filter(function (x) { return state[x]; }); send('choice', v, null, v.length + ' ' + T('items')); }; tail.appendChild(nx); }
      if (inp.optional) { var sk = el('button', 'aiv-o', '⏭ ' + T('skip')); sk.type = 'button'; sk.onclick = function () { send('choice', '__skip__', null, T('skip')); }; tail.appendChild(sk); }
      if (tail.children.length) box.appendChild(tail);
    } else {
      var t2 = el('div', 'aiv-big');
      if (inp.default) { var d = el('button', 'aiv-o', '↳ ' + T('useDef').replace('%s', inp.default)); d.type = 'button'; d.style.flex = 'none'; d.onclick = function () { send('text', inp.default, null, inp.default); }; t2.appendChild(d); }
      if (inp.optional) { var s2 = el('button', 'aiv-o', '⏭ ' + T('skip')); s2.type = 'button'; s2.style.flex = 'none'; s2.onclick = function () { send('choice', '__skip__', null, T('skip')); }; t2.appendChild(s2); }
      if (!t2.children.length) return;
      box.appendChild(t2);
    }
    promptEl = box; $stream.appendChild(box); scrollDown();
  }

  /* -------------------------------------------------------------- composer */
  function setComposer(inp) {
    var secret = !!(inp && inp.secret);
    $pw.style.display = secret ? '' : 'none'; $ta.style.display = secret ? 'none' : '';
    var ph = secret ? T('pwph') : ((inp && inp.placeholder) || T('ph'));
    $ta.placeholder = ph; $pw.placeholder = ph; $pw.value = '';
    if (inp && inp.default && (inp.kind === 'text' || inp.kind === 'date')) { $ta.value = inp.default; autosize(); }
    if (!isMobile() || (inp && (inp.kind === 'text' || inp.kind === 'password' || inp.kind === 'date' || inp.kind === 'confirmtext'))) {
      setTimeout(function () { (secret ? $pw : $ta).focus(); if (!secret && $ta.value) $ta.select(); }, 40);
    }
  }
  function autosize() { $ta.style.height = 'auto'; $ta.style.height = Math.min(140, $ta.scrollHeight) + 'px'; }
  function submit() {
    var secret = $pw.style.display !== 'none', v = secret ? $pw.value : $ta.value;
    if (!v.trim() && !(lastInput && lastInput.optional)) return;
    $ta.value = ''; $pw.value = ''; autosize();
    send('text', v, null, secret ? '••••••' : v);
  }
  $send.onclick = submit;
  $ta.addEventListener('input', autosize);
  $ta.addEventListener('keydown', function (e) { if (e.key === 'Enter' && !e.shiftKey && !e.isComposing) { e.preventDefault(); submit(); } });
  $pw.addEventListener('keydown', function (e) { if (e.key === 'Enter') { e.preventDefault(); submit(); } });

  /* --------------------------------------------------------------- actions */
  function runAction(a) {
    if (a.type === 'download') { var l = document.createElement('a'); l.href = a.url + '&client_ts=' + Date.now(); l.download = a.name || ''; document.body.appendChild(l); l.click(); l.remove(); }
    else if (a.type === 'download_zip') {
      fetch('/api/multi_download', { method: 'POST', headers: { 'Content-Type': 'application/json' }, body: JSON.stringify({ path: a.path, items: a.items }) })
        .then(function (r) { if (!r.ok) throw new Error(); return r.blob(); })
        .then(function (b) { var u = URL.createObjectURL(b), l = document.createElement('a'); l.href = u; l.download = 'selected_files.zip'; document.body.appendChild(l); l.click(); l.remove(); setTimeout(function () { URL.revokeObjectURL(u); }, 5000); })
        .catch(function () { addBot('❌ ' + T('failed'), 'error'); });
    }
    else if (a.type === 'relogin') { setTimeout(function () { location.href = '/'; }, 1500); }
    else if (a.type === 'upload') { uploadUI(a); }
  }
  function xhr(url, body, onProg) {
    return new Promise(function (res) {
      var x = new XMLHttpRequest(); x.open('POST', url);
      if (x.upload && onProg) x.upload.onprogress = function (e) { if (e.lengthComputable) onProg(e.loaded); };
      x.onload = function () { res({ ok: x.status >= 200 && x.status < 300, text: x.responseText }); };
      x.onerror = function () { res({ ok: false, text: '' }); }; x.send(body);
    });
  }
  function fsz(b) { var u = ['B', 'KB', 'MB', 'GB']; var i = 0; while (b >= 1024 && i < 3) { b /= 1024; i++; } return (i ? b.toFixed(1) : b) + ' ' + u[i]; }
  function uploadUI(a) {
    clearPrompt();
    var box = el('div', 'aiv-pr'), drop = el('label', 'aiv-drop'), inp = document.createElement('input'), list = el('div', 'aiv-up');
    inp.type = 'file'; inp.multiple = true; inp.style.display = 'none';
    drop.appendChild(el('span', 'i', '☁️')); drop.appendChild(el('span', null, T('drop'))); drop.appendChild(inp);
    ['dragover', 'dragenter'].forEach(function (ev) { drop.addEventListener(ev, function (e) { e.preventDefault(); drop.classList.add('over'); }); });
    ['dragleave', 'drop'].forEach(function (ev) { drop.addEventListener(ev, function (e) { e.preventDefault(); drop.classList.remove('over'); }); });
    drop.addEventListener('drop', function (e) { go(Array.prototype.slice.call(e.dataTransfer.files || [])); });
    inp.onchange = function () { go(Array.prototype.slice.call(inp.files || [])); inp.value = ''; };
    box.appendChild(drop); box.appendChild(list); promptEl = box; $stream.appendChild(box); scrollDown();
    async function go(files) {
      if (!files.length) return; var okN = 0, badN = 0;
      for (var i = 0; i < files.length; i++) { var r = await one(files[i], list, a); if (r) okN++; else badN++; }
      addBot((okN ? '✅ ' + okN + ' ' + T('items') + ' — ' + T('done') : '') + (badN ? ((okN ? '\n' : '') + '⚠️ ' + badN + ' ' + T('items') + ' — ' + T('failed')) : ''), badN ? 'warn' : 'success');
    }
  }
  async function one(f, list, a) {
    var row = el('div', 'aiv-uf'), n = el('div', 'n'), st = el('em', null, fsz(f.size)), pg = el('div', 'aiv-pg'), bar2 = el('div');
    n.appendChild(el('span', null, f.name)); n.appendChild(st); pg.appendChild(bar2); row.appendChild(n); row.appendChild(pg); list.appendChild(row); scrollDown();
    function fin(ok, t) { st.textContent = (ok ? '✅ ' : '❌ ') + t; if (ok) bar2.style.width = '100%'; return ok; }
    try {
      var ex = await (await fetch('/api/check_exists?dir=' + encodeURIComponent(a.dir) + '&filename=' + encodeURIComponent(f.name))).json();
      if (ex && ex.exists) return fin(false, T('exists'));
      var chunk = a.chunk || 8 * 1024 * 1024;
      if (f.size <= chunk) {
        var r = await xhr('/upload?dir=' + encodeURIComponent(a.dir) + '&filename=' + encodeURIComponent(f.name) + '&size=' + f.size, f, function (l) { bar2.style.width = Math.round(l * 100 / Math.max(1, f.size)) + '%'; });
        return r.ok ? fin(true, T('done')) : fin(false, (r.text || T('failed')).slice(0, 100));
      }
      var id = Math.random().toString(36).slice(2) + Date.now().toString(36), total = Math.ceil(f.size / chunk), sent = 0;
      for (var c = 0; c < total; c++) {
        var part = f.slice(c * chunk, Math.min(f.size, (c + 1) * chunk));
        var q = 'upload_id=' + id + '&filename=' + encodeURIComponent(f.name) + '&dir=' + encodeURIComponent(a.dir) + '&total_size=' + f.size + '&chunk_index=' + c + '&total_chunks=' + total;
        var base = sent;
        var rr = await xhr('/upload/chunk?' + q, part, function (l) { bar2.style.width = Math.round((base + l) * 100 / f.size) + '%'; });
        if (!rr.ok) { fetch('/upload/cancel', { method: 'POST', headers: { 'Content-Type': 'application/json' }, body: JSON.stringify({ upload_id: id }) }); var m = ''; try { m = JSON.parse(rr.text).msg; } catch (e) {} return fin(false, m || T('failed')); }
        sent += part.size;
      }
      var cr = await fetch('/upload/complete', { method: 'POST', headers: { 'Content-Type': 'application/json' }, body: JSON.stringify({ upload_id: id }) });
      var cj = await cr.json().catch(function () { return {}; });
      return cr.ok ? fin(true, T('done')) : fin(false, cj.msg || T('failed'));
    } catch (e) { return fin(false, T('failed')); }
  }

  /* ----------------------------------------------------------- tab switching */
  function showAi() {
    if (typeof window.tmSwitchView === 'function') { try { window.tmSwitchView('ai'); } catch (e) {} }
    ['filesView', 'tmView', 'myTasksView'].forEach(function (id) { var n = document.getElementById(id); if (n) n.style.display = 'none'; });
    document.querySelectorAll('.view-tab').forEach(function (b) { b.classList.toggle('active', b === tab); });
    view.style.display = ''; try { SS.setItem('ui-view', 'ai'); } catch (e) {}
    if (!started) {
      started = true; curLang = lang();
      if (histLang !== curLang) { hist = []; }                       /* never mix languages in one chat */
      hist.forEach(function (m) { addMsg(m.r, m.t, m.k, false); });
      relabel();
      send(hist.length ? 'menu' : 'start', null);
    }
    scrollDown();
  }
  tab.addEventListener('click', showAi);
  document.querySelectorAll('.view-tab').forEach(function (b) { if (b !== tab) b.addEventListener('click', function () { view.style.display = 'none'; }); });

  /* --------------------------------------------- live language switching */
  function onLang() {
    if (lang() === curLang) return;
    curLang = lang(); relabel();
    if (!started) return;
    if (task) { send('refresh', null); }                                /* keep the running task, redraw it in the new language */
    else { hist = []; saveHist(); $stream.innerHTML = ''; promptEl = null; send('start', null); }
  }
  try {
    if (typeof window.applyLanguage === 'function' && !window.applyLanguage.__ai) {
      var _al = window.applyLanguage;
      window.applyLanguage = function () { var r = _al.apply(this, arguments); try { onLang(); } catch (e) {} return r; };
      window.applyLanguage.__ai = true;
    }
  } catch (e) {}
  setInterval(onLang, 500);
  try { var mq = window.matchMedia && window.matchMedia('(max-width: 900px)'); if (mq && mq.addEventListener) mq.addEventListener('change', function () { if (lastInput && lastInput.kind === 'menu') renderPrompt(lastInput); }); } catch (e) {}

  relabel();
  try { if (SS.getItem('ui-view') === 'ai') setTimeout(showAi, 60); } catch (e) {}
})();
"""

# Vazirmatn variable font (wght 100-900), subset to Persian + Latin. License: SIL Open Font License 1.1
# https://github.com/rastikerdar/vazirmatn  - (c) The Vazirmatn Project Authors
FONT_B64 = """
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
"""
