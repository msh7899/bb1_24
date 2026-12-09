#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
chat.py  —  Text messenger for eleXify Byte Box (separate from videocall.py)
============================================================================

Install (one block at the very end of the app file, after the pwa block)
------------------------------------------------------------------------
    try:
        import chat
        chat.init_chat(app, globals())
    except Exception as _chat_err:
        print("[CHAT] disabled:", _chat_err)

What it does
------------
* Admin <-> user messages, admin-made groups, and user <-> user messages that the admin allows
  (per user switch + one master switch).  Everything is under /api/chat/* and /chat/*.
* Storage: SQLite (WAL) in ~/.eleXify/chat.db.  Messages are paged (40 at a time, older ones load when
  scrolling up), every query uses an index, and a background job keeps the database small:
  per-chat message cap, optional max age, a total size cap (oldest messages go first) and
  incremental vacuum.  Long histories therefore never slow the Pi down or fill the SD card.
* Many people writing at the same moment is safe: all writes go through one lock + short
  "BEGIN IMMEDIATE" transactions, message ids are strictly increasing, and every message carries a
  client key so a retry after a network glitch can never create a duplicate.
* Live delivery: one long-poll per open page (works on the offline hotspot, no WebSocket needed).
  The page shows an in-page toast + sound + unread badge and, over HTTPS, a system notification.
* Device notifications when the page is closed / the phone sleeps: Web Push (reuses the VAPID key of
  pwa.py, needs `pip3 install pywebpush` and internet on the device - e.g. through the VPS tunnel).
  A push is only sent to a device that is NOT polling at that moment, so nobody gets two alerts.
"""
import os
import sys
import json
import time
import queue
import hashlib
import secrets
import sqlite3
import threading
from collections import deque
from functools import wraps
from urllib.parse import urlparse

from flask import request, jsonify, Response, g as _fg

# ----------------------------------------------------------------------------
# Module state / limits
# ----------------------------------------------------------------------------
_G = {}
_app = None
_SW_MERGED = False             # chat notifications are shown by the app's main service worker

DB_NAME = "chat.db"
MAX_BODY_CHARS = 4000          # one message
MAX_REQ_BYTES = 64 * 1024
PAGE_SIZE = 40
RATE_N, RATE_WINDOW = 20, 10.0  # at most 20 messages / 10 s per user
MAX_POLL_PER_USER = 3          # open pages per account (each holds one server thread <= POLL_WAIT s)
POLL_WAIT = 25.0
POLL_BATCH = 100
ONLINE_SECONDS = 50.0          # a device that polled this recently shows its own alerts (no web push)
MAX_PUSH_SUBS = 400
PUSH_HOSTS = ("googleapis.com", "push.services.mozilla.com", "push.apple.com", "windows.com")

CFG_DEFAULTS = {
    "enabled": True,
    "allow_client_dm": True,       # master switch: users may message each other (also needs the per-user switch)
    "clients_msg_admin": True,     # users may message the admin
    "push_preview": True,          # show the text in device notifications
    "retention_max": 20000,        # messages kept per chat (oldest removed first)
    "retention_days": 0,           # 0 = keep by count only
    "db_max_mb": 300,              # hard cap of chat.db (oldest messages removed first)
    "max_groups": 50,
    "max_group_members": 100,
}

_lock = threading.Lock()       # guards the maps below
_conds = {}                    # uid -> Condition(_lock)
_wake = {}                     # uid -> int  (bumped on every event for that user)
_rev = {}                      # uid -> int  (bumped when the chat list / membership / deletions change)
_pollers = {}                  # uid -> open polls
_last_poll = {}                # (uid, device id) -> monotonic time of last poll
_rate = {}                     # uid -> deque of send times
_wlock = threading.RLock()     # one writer at a time (SQLite allows only one anyway)
_pool = queue.LifoQueue()
_cfg_cache = {"t": 0.0, "v": None}
_auth_cache = {"t": 0.0, "v": {}}
_pq = queue.Queue(maxsize=4000)
_push_state = {"last": [], "sent": 0, "failed": 0}


# ----------------------------------------------------------------------------
# Small helpers
# ----------------------------------------------------------------------------
def _gv(name):
    return _G[name]


def _err(msg, code=400):
    return jsonify({"ok": False, "msg": msg}), code


def _body():
    b = request.get_json(silent=True)
    return b if isinstance(b, dict) else {}


def _clean_line(v, n):
    s = "".join(ch for ch in str(v or "") if ch >= " " and ch != "\x7f")
    return s.strip()[:n]


def _clean_text(v, n):
    s = str(v or "").replace("\r\n", "\n").replace("\r", "\n")
    s = "".join(ch for ch in s if ch == "\n" or ch == "\t" or (ch >= " " and ch != "\x7f"))
    return s.strip()[:n]


def _int(v, default=0, lo=None, hi=None):
    try:
        x = int(v)
    except (TypeError, ValueError):
        return default
    if lo is not None:
        x = max(lo, x)
    if hi is not None:
        x = min(hi, x)
    return x


def _log(action, detail="", ident=None):
    try:
        fn = _G.get("log_activity")
        if fn:
            ip = ""
            try:
                ip = request.remote_addr or ""
            except Exception:
                pass
            fn(action, detail, username=(ident or {}).get("name") or "", ip=ip)
    except Exception:
        pass


# ----------------------------------------------------------------------------
# Database (pooled connections, WAL, one writer lock)
# ----------------------------------------------------------------------------
def _db_path():
    return os.path.join(_gv("SETTINGS_DIR"), DB_NAME)


def _new_conn():
    c = sqlite3.connect(_db_path(), timeout=10, isolation_level=None, check_same_thread=False)
    c.row_factory = sqlite3.Row
    c.execute("PRAGMA busy_timeout=8000")
    c.execute("PRAGMA journal_mode=WAL")
    c.execute("PRAGMA synchronous=NORMAL")
    c.execute("PRAGMA foreign_keys=ON")
    c.execute("PRAGMA temp_store=MEMORY")
    c.execute("PRAGMA cache_size=-2048")
    return c


class _Conn(object):
    def __enter__(self):
        try:
            self.c = _pool.get_nowait()
        except queue.Empty:
            self.c = _new_conn()
        return self.c

    def __exit__(self, *exc):
        try:
            if self.c.in_transaction:
                self.c.execute("ROLLBACK")
        except Exception:
            pass
        if _pool.qsize() < 6:
            _pool.put(self.c)
        else:
            try:
                self.c.close()
            except Exception:
                pass
        return False


def _db():
    return _Conn()


class _Write(object):
    """with _write() as c:  -> serialised, one short IMMEDIATE transaction (commit on success)."""
    def __enter__(self):
        _wlock.acquire()
        self.h = _Conn()
        self.c = self.h.__enter__()
        try:
            self.c.execute("BEGIN IMMEDIATE")
        except Exception:
            self.h.__exit__(None, None, None)
            _wlock.release()
            raise
        return self.c

    def __exit__(self, et, ev, tb):
        try:
            if et is None:
                self.c.execute("COMMIT")
            else:
                self.c.execute("ROLLBACK")
        finally:
            self.h.__exit__(None, None, None)
            _wlock.release()
        return False


def _write():
    return _Write()


SCHEMA = """
CREATE TABLE IF NOT EXISTS conv(
  id INTEGER PRIMARY KEY AUTOINCREMENT,
  kind TEXT NOT NULL,
  title TEXT NOT NULL DEFAULT '',
  dm_key TEXT UNIQUE,
  readonly INTEGER NOT NULL DEFAULT 0,
  created_by TEXT NOT NULL DEFAULT '',
  created_ts REAL NOT NULL DEFAULT 0,
  last_id INTEGER NOT NULL DEFAULT 0,
  last_ts REAL NOT NULL DEFAULT 0
);
CREATE TABLE IF NOT EXISTS member(
  conv_id INTEGER NOT NULL REFERENCES conv(id) ON DELETE CASCADE,
  uid TEXT NOT NULL,
  joined_ts REAL NOT NULL DEFAULT 0,
  last_read INTEGER NOT NULL DEFAULT 0,
  muted INTEGER NOT NULL DEFAULT 0,
  PRIMARY KEY(conv_id, uid)
);
CREATE INDEX IF NOT EXISTS member_uid ON member(uid, conv_id);
CREATE TABLE IF NOT EXISTS msg(
  id INTEGER PRIMARY KEY AUTOINCREMENT,
  conv_id INTEGER NOT NULL REFERENCES conv(id) ON DELETE CASCADE,
  sender TEXT NOT NULL,
  sender_name TEXT NOT NULL DEFAULT '',
  body TEXT NOT NULL,
  ts REAL NOT NULL,
  deleted INTEGER NOT NULL DEFAULT 0,
  ckey TEXT
);
CREATE INDEX IF NOT EXISTS msg_conv ON msg(conv_id, id);
CREATE INDEX IF NOT EXISTS msg_ts ON msg(ts);
CREATE UNIQUE INDEX IF NOT EXISTS msg_ckey ON msg(sender, ckey) WHERE ckey IS NOT NULL;
CREATE TABLE IF NOT EXISTS perm(uid TEXT PRIMARY KEY, allow_dm INTEGER NOT NULL DEFAULT 0);
CREATE TABLE IF NOT EXISTS kv(k TEXT PRIMARY KEY, v TEXT);
CREATE TABLE IF NOT EXISTS push(
  endpoint TEXT PRIMARY KEY, uid TEXT NOT NULL, did TEXT NOT NULL DEFAULT '',
  p256dh TEXT NOT NULL, auth TEXT NOT NULL, lang TEXT NOT NULL DEFAULT 'en', ts REAL NOT NULL DEFAULT 0
);
CREATE INDEX IF NOT EXISTS push_uid ON push(uid);
CREATE INDEX IF NOT EXISTS push_did ON push(did);
"""


def _init_db():
    os.makedirs(_gv("SETTINGS_DIR"), exist_ok=True)
    fresh = not os.path.exists(_db_path())
    c = _new_conn()
    try:
        if fresh:
            c.execute("PRAGMA auto_vacuum=INCREMENTAL")     # only possible before the first table exists
        c.executescript(SCHEMA)
        # integrity check: a corrupt file (power loss on the SD card) is moved away instead of crashing the app
        row = c.execute("PRAGMA quick_check").fetchone()
        if row and str(row[0]).lower() != "ok":
            raise sqlite3.DatabaseError("quick_check: %s" % row[0])
    except sqlite3.DatabaseError as e:
        print("[CHAT] database damaged (%s) - starting a new one" % e)
        try:
            c.close()
        except Exception:
            pass
        try:
            os.replace(_db_path(), _db_path() + ".damaged-%d" % int(time.time()))
        except Exception:
            pass
        c = _new_conn()
        c.execute("PRAGMA auto_vacuum=INCREMENTAL")
        c.executescript(SCHEMA)
    finally:
        try:
            c.close()
        except Exception:
            pass


# ----------------------------------------------------------------------------
# Settings (kv table, cached 3 s)
# ----------------------------------------------------------------------------
def _cfg():
    now = time.time()
    if _cfg_cache["v"] is not None and now - _cfg_cache["t"] < 3:
        return _cfg_cache["v"]
    v = dict(CFG_DEFAULTS)
    try:
        with _db() as c:
            r = c.execute("SELECT v FROM kv WHERE k='settings'").fetchone()
        if r:
            d = json.loads(r["v"])
            if isinstance(d, dict):
                v.update({k: d[k] for k in CFG_DEFAULTS if k in d})
    except Exception:
        pass
    v["enabled"] = bool(v["enabled"])
    for k in ("allow_client_dm", "clients_msg_admin", "push_preview"):
        v[k] = bool(v[k])
    v["retention_max"] = _int(v["retention_max"], 20000, 100, 1000000)
    v["retention_days"] = _int(v["retention_days"], 0, 0, 3650)
    v["db_max_mb"] = _int(v["db_max_mb"], 300, 20, 100000)
    v["max_groups"] = _int(v["max_groups"], 50, 1, 500)
    v["max_group_members"] = _int(v["max_group_members"], 100, 2, 1000)
    _cfg_cache["v"], _cfg_cache["t"] = v, now
    return v


def _save_cfg(d):
    cur = dict(_cfg())
    cur.update({k: d[k] for k in CFG_DEFAULTS if k in d})
    with _write() as c:
        c.execute("INSERT INTO kv(k,v) VALUES('settings',?) ON CONFLICT(k) DO UPDATE SET v=excluded.v", (json.dumps(cur),))
    _cfg_cache["v"] = None


# ----------------------------------------------------------------------------
# Identity / people
# ----------------------------------------------------------------------------
def _auth_map():
    """{cid: username}, refreshed at most every 3 s (polls are frequent)."""
    now = time.time()
    if now - _auth_cache["t"] < 3 and _auth_cache["v"] is not None:
        return _auth_cache["v"]
    m = {}
    try:
        for cid, d in (_gv("get_client_auth")() or {}).items():
            if isinstance(d, dict):
                m[str(cid)] = _clean_line(d.get("username") or "member", 40) or "member"
    except Exception:
        return _auth_cache["v"] or {}
    _auth_cache["v"], _auth_cache["t"] = m, now
    return m


def _admin_name():
    try:
        return _clean_line(_gv("load_settings")().get("admin_user") or "admin", 40) or "admin"
    except Exception:
        return "admin"


def _identity():
    cached = getattr(_fg, "_chat_ident", False)
    if cached is not False:
        return cached
    ident = None
    try:
        if _gv("is_logged_in")():
            ident = {"uid": "admin", "name": _admin_name(), "role": "admin", "cid": None}
        else:
            cid = _gv("get_current_client_id")()
            if cid:
                nm = _auth_map().get(str(cid))
                if nm:
                    ident = {"uid": "c:" + str(cid), "name": nm, "role": "member", "cid": str(cid)}
    except Exception:
        ident = None
    _fg._chat_ident = ident
    return ident


def _uid_exists(uid):
    if uid == "admin":
        return True
    return uid.startswith("c:") and uid[2:] in _auth_map()


def _name_of(uid, fallback=""):
    if uid == "admin":
        return _admin_name()
    if uid.startswith("c:"):
        return _auth_map().get(uid[2:]) or fallback or "(deleted)"
    return fallback or uid


def _allowed_dm_set():
    with _db() as c:
        return {r["uid"] for r in c.execute("SELECT uid FROM perm WHERE allow_dm=1")}


def _dm_allowed(a, b, cfg=None, allowed=None):
    """May a and b exchange direct messages?  (the admin side is never blocked, users need the switches)"""
    if a == b or not _uid_exists(a) or not _uid_exists(b):
        return False
    cfg = cfg or _cfg()
    if a == "admin":
        return True                                   # the admin may always write to any user
    if b == "admin":
        return bool(cfg["clients_msg_admin"])         # a user writing to the admin
    if not cfg["allow_client_dm"]:
        return False
    allowed = allowed if allowed is not None else _allowed_dm_set()
    return a in allowed and b in allowed


# ----------------------------------------------------------------------------
# Wake-ups
# ----------------------------------------------------------------------------
def _notify(uids, rev=False):
    with _lock:
        for u in set(uids):
            _wake[u] = _wake.get(u, 0) + 1
            if rev:
                _rev[u] = _rev.get(u, 0) + 1
            c = _conds.get(u)
            if c is not None:
                c.notify_all()


def _members_of(conv_id, c=None):
    if c is None:
        with _db() as cc:
            return [r["uid"] for r in cc.execute("SELECT uid FROM member WHERE conv_id=?", (conv_id,))]
    return [r["uid"] for r in c.execute("SELECT uid FROM member WHERE conv_id=?", (conv_id,))]


# ----------------------------------------------------------------------------
# Serialisation
# ----------------------------------------------------------------------------
def _mjson(r, me):
    mine = r["sender"] == me
    d = {"id": r["id"], "conv": r["conv_id"], "sender": r["sender"],
         "name": _name_of(r["sender"], r["sender_name"]),
         "body": "" if r["deleted"] else r["body"], "ts": r["ts"],
         "deleted": bool(r["deleted"]), "mine": mine}
    if mine and r["ckey"]:
        d["ckey"] = r["ckey"]
    return d


def _can_post(me, role, conv, members, cfg, allowed=None):
    if conv["kind"] == "group":
        if me not in members:
            return False
        return (not conv["readonly"]) or role == "admin"
    if me not in members or len(members) != 2:
        return False
    other = [u for u in members if u != me]
    return bool(other) and _dm_allowed(me, other[0], cfg, allowed)


ONLINE_DOT_SECONDS = 45.0


def _is_online(uid):
    """Green dot: the person has the chat open right now (admin or user) or, for users, the file manager is open."""
    if not uid:
        return False
    now = time.monotonic()
    with _lock:
        if _pollers.get(uid, 0) > 0:
            return True
        for (u, _d), t in list(_last_poll.items()):
            if u == uid and now - t < ONLINE_DOT_SECONDS:
                return True
    if uid.startswith("c:"):
        try:
            pres = _G.get("_presence_summary")
            return bool(pres and pres(uid[2:])["online"])
        except Exception:
            return False
    return False


def _conv_list(me, role):
    cfg = _cfg()
    allowed = _allowed_dm_set()
    with _db() as c:
        rows = c.execute(
            "SELECT c.id,c.kind,c.title,c.readonly,c.last_id,c.last_ts,mb.last_read,mb.muted,"
            " (SELECT COUNT(*) FROM (SELECT 1 FROM msg x WHERE x.conv_id=c.id AND x.id>mb.last_read"
            "   AND x.sender<>? AND x.deleted=0 LIMIT 100)) AS unread"
            " FROM member mb JOIN conv c ON c.id=mb.conv_id WHERE mb.uid=?"
            " ORDER BY c.last_ts DESC, c.id DESC LIMIT 300", (me, me)).fetchall()
        ids = [r["id"] for r in rows]
        mem = {}
        if ids:
            q = ",".join("?" * len(ids))
            for r in c.execute("SELECT conv_id,uid FROM member WHERE conv_id IN (%s)" % q, ids):
                mem.setdefault(r["conv_id"], []).append(r["uid"])
        lastids = [r["last_id"] for r in rows if r["last_id"]]
        last = {}
        if lastids:
            q = ",".join("?" * len(lastids))
            for r in c.execute("SELECT id,conv_id,sender,sender_name,body,ts,deleted,ckey FROM msg WHERE id IN (%s)" % q, lastids):
                last[r["id"]] = r
    out = []
    for r in rows:
        members = mem.get(r["id"], [])
        peer = None
        title = r["title"]
        if r["kind"] == "dm":
            others = [u for u in members if u != me]
            peer = others[0] if others else None
            title = _name_of(peer, "") if peer else "(deleted)"
        lm = last.get(r["last_id"])
        out.append({
            "id": r["id"], "kind": r["kind"], "title": title, "peer": peer,
            "online": bool(peer and _is_online(peer)),
            "readonly": bool(r["readonly"]), "muted": bool(r["muted"]),
            "unread": r["unread"], "last_ts": r["last_ts"], "members": len(members),
            "can_post": _can_post(me, role, {"kind": r["kind"], "readonly": r["readonly"]}, members, cfg, allowed),
            "last": (None if not lm else {"id": lm["id"], "name": _name_of(lm["sender"], lm["sender_name"]),
                                           "body": "" if lm["deleted"] else lm["body"][:140],
                                           "deleted": bool(lm["deleted"]), "mine": lm["sender"] == me, "ts": lm["ts"]}),
        })
    return out


def _max_msg_id():
    with _db() as c:
        r = c.execute("SELECT COALESCE(MAX(id),0) AS m FROM msg").fetchone()
    return int(r["m"])


def _my_conv(c, me, conv_id):
    return c.execute("SELECT c.*, mb.last_read, mb.muted FROM conv c JOIN member mb ON mb.conv_id=c.id AND mb.uid=? WHERE c.id=?",
                     (me, conv_id)).fetchone()


# ----------------------------------------------------------------------------
# Sending (the only place a message is created)
# ----------------------------------------------------------------------------
def _rate_ok(uid):
    now = time.monotonic()
    with _lock:
        dq = _rate.setdefault(uid, deque())
        while dq and now - dq[0] > RATE_WINDOW:
            dq.popleft()
        if len(dq) >= RATE_N:
            return False
        dq.append(now)
        return True


def _send(ident, conv_id, text, ckey):
    me = ident["uid"]
    cfg = _cfg()
    allowed = _allowed_dm_set()
    with _write() as c:
        conv = c.execute("SELECT * FROM conv WHERE id=?", (conv_id,)).fetchone()
        if not conv:
            return None, ("Conversation not found", 404)
        members = _members_of(conv_id, c)
        if me not in members:
            return None, ("Conversation not found", 404)
        if not _can_post(me, ident["role"], conv, members, cfg, allowed):
            return None, ("You are not allowed to write in this conversation", 403)
        if ckey:
            dup = c.execute("SELECT * FROM msg WHERE sender=? AND ckey=?", (me, ckey)).fetchone()
            if dup:                                   # retry of a message that already arrived
                return (dup, members, False), None
        ts = time.time()
        cur = c.execute("INSERT INTO msg(conv_id,sender,sender_name,body,ts,ckey) VALUES(?,?,?,?,?,?)",
                        (conv_id, me, ident["name"], text, ts, ckey or None))
        mid = cur.lastrowid
        c.execute("UPDATE conv SET last_id=?, last_ts=? WHERE id=?", (mid, ts, conv_id))
        c.execute("UPDATE member SET last_read=? WHERE conv_id=? AND uid=?", (mid, conv_id, me))
        row = c.execute("SELECT * FROM msg WHERE id=?", (mid,)).fetchone()
    return (row, members, True), None


def _after_send(row, members, ident):
    _notify(members, rev=False)
    try:
        _enqueue_push(row, members)
    except Exception as e:
        print("[CHAT] push enqueue failed:", e)


# ----------------------------------------------------------------------------
# Web Push (reuses pwa.py's VAPID key)
# ----------------------------------------------------------------------------
def _pwa():
    return sys.modules.get("pwa")


def _push_ready():
    p = _pwa()
    try:
        return bool(p is not None and p._push_init())
    except Exception:
        return False


def _push_key():
    p = _pwa()
    try:
        if p is not None and p._push_init():
            return p._push.get("pub") or ""
    except Exception:
        pass
    return ""


def _endpoint_ok(ep):
    try:
        u = urlparse(ep)
        h = u.hostname or ""
        return isinstance(ep, str) and len(ep) < 1024 and u.scheme == "https" and any(h == x or h.endswith("." + x) for x in PUSH_HOSTS)
    except Exception:
        return False


def _b64ok(v, n):
    return isinstance(v, str) and 8 <= len(v) <= n and all(ch.isalnum() or ch in "-_=" for ch in v)


def _enqueue_push(row, members):
    cfg = _cfg()
    with _db() as c:
        muted = {r["uid"] for r in c.execute("SELECT uid FROM member WHERE conv_id=? AND muted=1", (row["conv_id"],))}
        conv = c.execute("SELECT kind,title FROM conv WHERE id=?", (row["conv_id"],)).fetchone()
    targets = [u for u in members if u != row["sender"] and u not in muted]
    if not targets or not conv:
        return
    try:
        _pq.put_nowait({"conv": row["conv_id"], "kind": conv["kind"], "gtitle": conv["title"], "sender": row["sender"],
                        "sname": _name_of(row["sender"], row["sender_name"]),
                        "body": row["body"] if cfg["push_preview"] else "", "targets": targets, "ts": time.monotonic()})
    except queue.Full:
        pass


def _webpush(rec, payload):
    p = _pwa()
    from pywebpush import webpush, WebPushException
    try:
        webpush(subscription_info={"endpoint": rec["endpoint"], "keys": {"p256dh": rec["p256dh"], "auth": rec["auth"]}},
                data=json.dumps(payload), vapid_private_key=p._push["path"], vapid_claims={"sub": p._push["contact"]},
                ttl=86400, headers={"Urgency": "high", "Topic": "c%d" % payload.get("conv", 0)}, timeout=10)
        return True, "sent"
    except WebPushException as e:
        code = getattr(getattr(e, "response", None), "status_code", None)
        if code in (404, 410):
            try:
                with _write() as c:
                    c.execute("DELETE FROM push WHERE endpoint=?", (rec["endpoint"],))
            except Exception:
                pass
        return False, "HTTP %s" % code
    except Exception as e:
        return False, "network: %s" % str(e)[:120]


def _push_worker():
    pending = {}                     # (uid, conv) -> aggregated job
    while True:
        try:
            try:
                it = _pq.get(timeout=1.2 if pending else 5)
                for u in it["targets"]:
                    k = (u, it["conv"])
                    j = pending.get(k)
                    if j is None:
                        pending[k] = {"it": it, "n": 1, "t": time.monotonic()}
                    else:
                        j["it"], j["n"] = it, j["n"] + 1
                # keep collecting while messages arrive quickly - but never hold a push longer than 3 s
                if time.monotonic() - min(j["t"] for j in pending.values()) < 3.0:
                    continue
            except queue.Empty:
                pass
            if not pending:
                continue
            batch, pending = pending, {}
            if not _push_ready():
                continue
            jobs = []
            pw = _pwa()
            try:
                with pw._subs_lock:
                    pw_subs = list(pw._load_subs().values())     # the devices that already receive call alerts
            except Exception:
                pw_subs = []
            with _db() as c:
                for (uid, conv), j in batch.items():
                    it = j["it"]
                    title = it["gtitle"] if it["kind"] == "group" else it["sname"]
                    body = it["body"]
                    if it["kind"] == "group" and body:
                        body = "%s: %s" % (it["sname"], body)
                    payload = {"type": "chat", "conv": conv, "title": title or "Byte Box",
                               "body": (body[:140] if body else ""), "count": j["n"],
                               "preview": bool(body), "url": "/?chat=%d" % conv}
                    recs = {}
                    for r in pw_subs:                              # same devices + same sender as call alerts
                        if r.get("uid") == uid and r.get("endpoint") and isinstance(r.get("keys"), dict):
                            recs[r["endpoint"]] = {"endpoint": r["endpoint"], "keys": r["keys"], "uid": uid, "ttl": 86400}
                    for s in c.execute("SELECT * FROM push WHERE uid=?", (uid,)).fetchall():
                        recs.setdefault(s["endpoint"], {"endpoint": s["endpoint"], "uid": uid, "ttl": 86400,
                                                        "keys": {"p256dh": s["p256dh"], "auth": s["auth"]}})
                    # no "is the page open" check here: the service worker itself stays silent when a visible
                    # window shows the message, exactly like it does for call alerts
                    for rec in recs.values():
                        jobs.append((rec, payload))
            if jobs:
                try:
                    pw._ensure_clock()
                except Exception:
                    pass
                try:
                    res = pw._send_many(jobs)
                except Exception as e:
                    print("[CHAT] push send:", e)
                    res = [False] * len(jobs)
                ok_n = sum(1 for x in res if x)
                _push_state["last"].append({"t": int(time.time()), "ok": ok_n > 0, "info": "%d/%d" % (ok_n, len(jobs))})
                del _push_state["last"][:-20]
                _push_state["sent"] += ok_n
                _push_state["failed"] += len(jobs) - ok_n
                print("[CHAT] push: message alert -> %d/%d device(s) reached" % (ok_n, len(jobs)))
        except Exception as e:
            print("[CHAT] push worker:", e)
            time.sleep(2)


# ----------------------------------------------------------------------------
# Maintenance: retention, size cap, orphans, vacuum
# ----------------------------------------------------------------------------
def _db_bytes():
    n = 0
    for suf in ("", "-wal", "-shm"):
        try:
            n += os.path.getsize(_db_path() + suf)
        except OSError:
            pass
    return n


def _maintain():
    cfg = _cfg()
    removed = 0
    # 1) users that were deleted: their chats, memberships, permissions and push devices
    live = {"c:" + k for k in _auth_map().keys()}
    changed_users = set()
    with _write() as c:
        for r in c.execute("SELECT DISTINCT uid FROM member WHERE uid LIKE 'c:%'").fetchall():
            if r["uid"] not in live:
                changed_users.update(_members_of_uid(c, r["uid"]))
                c.execute("DELETE FROM conv WHERE kind='dm' AND id IN (SELECT conv_id FROM member WHERE uid=?)", (r["uid"],))
                c.execute("DELETE FROM member WHERE uid=?", (r["uid"],))
        for r in c.execute("SELECT uid FROM perm WHERE uid LIKE 'c:%'").fetchall():
            if r["uid"] not in live:
                c.execute("DELETE FROM perm WHERE uid=?", (r["uid"],))
        for r in c.execute("SELECT DISTINCT uid FROM push WHERE uid LIKE 'c:%'").fetchall():
            if r["uid"] not in live:
                c.execute("DELETE FROM push WHERE uid=?", (r["uid"],))
        c.execute("DELETE FROM push WHERE ts<?", (time.time() - 60 * 86400,))
    if changed_users:
        _notify(changed_users, rev=True)
    # 2) per-chat cap
    cap = cfg["retention_max"]
    with _db() as c:
        big = c.execute("SELECT conv_id, COUNT(*) AS n FROM msg GROUP BY conv_id HAVING n>?", (cap,)).fetchall()
    for r in big:
        removed += _delete_oldest(conv_id=r["conv_id"], count=r["n"] - cap)
    # 3) age
    if cfg["retention_days"] > 0:
        limit = time.time() - cfg["retention_days"] * 86400
        while True:
            with _write() as c:
                n = c.execute("DELETE FROM msg WHERE id IN (SELECT id FROM msg WHERE ts<? LIMIT 2000)", (limit,)).rowcount
            removed += n
            if n < 2000:
                break
    # 4) total size cap (oldest first, 10 % per round)
    for _ in range(8):
        if _db_bytes() <= cfg["db_max_mb"] * 1048576:
            break
        with _db() as c:
            tot = c.execute("SELECT COUNT(*) AS n FROM msg").fetchone()["n"]
        if tot < 50:
            break
        removed += _delete_oldest(conv_id=None, count=max(25, tot // 10))
        _reclaim()
    if removed:
        _reclaim()
        print("[CHAT] cleanup: %d old message(s) removed" % removed)
    # 5) stale poll marks / rate buckets
    now = time.monotonic()
    with _lock:
        for k in [k for k, t in _last_poll.items() if now - t > 3600]:
            _last_poll.pop(k, None)
        for k in [k for k, dq in _rate.items() if not dq or now - dq[-1] > 600]:
            _rate.pop(k, None)
    try:
        with _db() as c:
            c.execute("PRAGMA wal_checkpoint(TRUNCATE)")
    except Exception:
        pass


def _members_of_uid(c, uid):
    return [r["uid"] for r in c.execute(
        "SELECT DISTINCT m2.uid FROM member m1 JOIN member m2 ON m1.conv_id=m2.conv_id WHERE m1.uid=?", (uid,))]


def _delete_oldest(conv_id, count):
    done = 0
    while count > 0:
        step = min(count, 2000)
        with _write() as c:
            if conv_id is None:
                n = c.execute("DELETE FROM msg WHERE id IN (SELECT id FROM msg ORDER BY id LIMIT ?)", (step,)).rowcount
            else:
                n = c.execute("DELETE FROM msg WHERE id IN (SELECT id FROM msg WHERE conv_id=? ORDER BY id LIMIT ?)",
                              (conv_id, step)).rowcount
        done += n
        count -= step
        if n < step:
            break
    return done


def _reclaim():
    try:
        with _wlock:
            with _db() as c:
                c.execute("PRAGMA incremental_vacuum(2000)")
                c.execute("PRAGMA wal_checkpoint(TRUNCATE)")
    except Exception:
        pass


def _maint_worker():
    time.sleep(45)
    while True:
        try:
            _maintain()
        except Exception as e:
            print("[CHAT] maintenance:", e)
        time.sleep(600)


# ----------------------------------------------------------------------------
# Service worker for device notifications (own scope: /chat/ - independent from the call SW)
# ----------------------------------------------------------------------------
SW_JS = r"""
self.addEventListener('install', function(e){ self.skipWaiting(); });
self.addEventListener('activate', function(e){ e.waitUntil(self.clients.claim()); });
self.addEventListener('push', function(e){
  var d = {};
  try { d = e.data ? e.data.json() : {}; } catch (x) {}
  if (d.type !== 'chat') return;
  var ua = (self.navigator && self.navigator.userAgent) || '';
  var strict = /iPhone|iPad|Macintosh/.test(ua) && !/Chrome\//.test(ua);   // Safari must always show something
  e.waitUntil(self.clients.matchAll({type: 'window', includeUncontrolled: true}).then(function(list){
    var seen = list.some(function(c){ return c.visibilityState === 'visible'; });
    if (seen && !strict) return;                      // the open page shows its own alert
    var n = d.count || 1;
    var body = d.body || '';
    if (n > 1) body = (body ? body + '  ' : '') + '(+' + (n - 1) + ')';
    return self.registration.showNotification(d.title || 'Byte Box', {
      body: body, tag: 'elxchat-' + (d.conv || 0), renotify: true,
      icon: '/pwa/icon-192.png', data: {conv: d.conv || 0, url: d.url || '/?chat=0'}
    });
  }));
});
self.addEventListener('pushsubscriptionchange', function(e){
  e.waitUntil((async function(){
    try {
      var old = e.oldSubscription, key = old && old.options && old.options.applicationServerKey;
      if (!key) return;
      var sub = e.newSubscription || await self.registration.pushManager.subscribe({userVisibleOnly: true, applicationServerKey: key});
      await fetch('/api/chat/push/subscribe', {method: 'POST', credentials: 'same-origin',
        headers: {'Content-Type': 'application/json', 'X-Requested-With': 'elexify-chat'},
        body: JSON.stringify({sub: sub.toJSON(), old_endpoint: old.endpoint, lang: /^fa/i.test(self.navigator.language || '') ? 'fa' : 'en'})});
    } catch (x) {}
  })());
});
self.addEventListener('notificationclick', function(e){
  e.notification.close();
  var d = e.notification.data || {};
  e.waitUntil((async function(){
    var list = await self.clients.matchAll({type: 'window', includeUncontrolled: true});
    for (var i = 0; i < list.length; i++) {
      try { await list[i].focus(); list[i].postMessage({type: 'elxchat-open', conv: d.conv}); return; } catch (x) {}
    }
    if (self.clients.openWindow) await self.clients.openWindow(d.url || '/?chat=0');
  })());
});
"""


# Chat part that is appended to the app's main service worker (/call/sw.js, scope "/"), so that chat
# notifications are shown by the installed app itself and not by a separate worker.
SW_ADDON = r"""
/* ---- chat.py: chat notifications (shown by the installed app) ---- */
self.addEventListener('push', function (e) {
  var d = {};
  try { d = e.data ? e.data.json() : {}; } catch (x) {}
  if (d.type !== 'chat') return;
  var ua = (self.navigator && self.navigator.userAgent) || '';
  var strict = /iPhone|iPad|Macintosh/.test(ua) && !/Chrome\//.test(ua);
  e.waitUntil(self.clients.matchAll({type: 'window', includeUncontrolled: true}).then(function (list) {
    var seen = list.some(function (c) { return c.visibilityState === 'visible'; });
    if (seen && !strict) return;
    var n = d.count || 1, body = d.body || '';
    if (n > 1) body = (body ? body + '  ' : '') + '(+' + (n - 1) + ')';
    return self.registration.showNotification(d.title || 'Byte Box', {
      body: body, tag: 'elxchat-' + (d.conv || 0), renotify: true, icon: '/pwa/icon-192.png', badge: '/pwa/icon-192.png',
      data: {chat: true, conv: d.conv || 0, url: d.url || '/?chat=0'}
    });
  }));
});
self.addEventListener('pushsubscriptionchange', function (e) {
  e.waitUntil((async function () {
    try {
      var old = e.oldSubscription, key = old && old.options && old.options.applicationServerKey;
      if (!key) return;
      var sub = e.newSubscription || await self.registration.pushManager.subscribe({userVisibleOnly: true, applicationServerKey: key});
      await fetch('/api/chat/push/subscribe', {method: 'POST', credentials: 'same-origin',
        headers: {'Content-Type': 'application/json', 'X-Requested-With': 'elexify-chat'},
        body: JSON.stringify({sub: sub.toJSON(), old_endpoint: old.endpoint, lang: /^fa/i.test(self.navigator.language || '') ? 'fa' : 'en'})});
    } catch (x) {}
  })());
});
self.addEventListener('notificationclick', function (e) {
  var d = e.notification.data || {};
  if (!d.chat) return;
  e.notification.close();
  e.waitUntil((async function () {
    var list = await self.clients.matchAll({type: 'window', includeUncontrolled: true});
    for (var i = 0; i < list.length; i++) {
      try { await list[i].focus(); list[i].postMessage({type: 'elxchat-open', conv: d.conv}); return; } catch (x) {}
    }
    if (self.clients.openWindow) await self.clients.openWindow(d.url || '/?chat=0');
  })());
});
"""

def _merge_into_main_sw():
    """True when the chat code was added to the call/app service worker (videocall.py + pwa.py)."""
    vc = sys.modules.get("videocall")
    if vc is None or not hasattr(vc, "SW_JS"):
        return False
    if "chat.py: chat notifications" not in vc.SW_JS:
        marker = "const d = e.notification.data || {};"
        if marker in vc.SW_JS:
            # the call worker must not react to clicks on chat notifications
            vc.SW_JS = vc.SW_JS.replace(marker, marker + "\n  if (d.chat) return;", 1)
        vc.SW_JS = vc.SW_JS + "\n" + SW_ADDON
    return True


# ----------------------------------------------------------------------------
# Routes
# ----------------------------------------------------------------------------
def _install(app):
    def route(rule, methods=("GET",), admin=False, always=False):
        def deco(fn):
            @wraps(fn)
            def w(*a, **k):
                ident = _identity()
                if ident is None:
                    return _err("Unauthorized", 401)
                cfg = _cfg()
                if admin and ident["role"] != "admin":
                    return _err("Admin only", 403)
                if not cfg["enabled"] and not always:
                    return _err("Messaging is turned off", 403)
                if request.method == "POST":
                    if request.headers.get("X-Requested-With") != "elexify-chat":
                        return _err("Bad request", 400)
                    if (request.content_length or 0) > MAX_REQ_BYTES:
                        return _err("Too large", 413)
                return fn(ident, cfg, *a, **k)
            app.add_url_rule(rule, endpoint="chat_" + fn.__name__, view_func=w, methods=list(methods))
            return w
        return deco

    def live_uids():
        return ["c:" + k for k in _auth_map().keys()] + ["admin"]

    # ---- init ------------------------------------------------------------
    @route("/api/chat/init", always=True)
    def init(ident, cfg):
        me = ident["uid"]
        cursor = _max_msg_id()
        rev = _rev.get(me, 0)
        convs = _conv_list(me, ident["role"]) if cfg["enabled"] else []
        key = _push_key() if cfg["enabled"] else ""
        return jsonify({"ok": True, "enabled": cfg["enabled"],
                        "me": {"uid": me, "name": ident["name"], "role": ident["role"]},
                        "cfg": {"allow_client_dm": cfg["allow_client_dm"], "clients_msg_admin": cfg["clients_msg_admin"],
                                "max_len": MAX_BODY_CHARS, "page": PAGE_SIZE},
                        "conversations": convs, "cursor": cursor, "rev": rev,
                        "push": {"ready": bool(key), "key": key, "sw": "/call/sw.js" if _SW_MERGED else "/chat/sw.js"}})

    @route("/api/chat/conversations")
    def conversations(ident, cfg):
        return jsonify({"ok": True, "conversations": _conv_list(ident["uid"], ident["role"]),
                        "rev": _rev.get(ident["uid"], 0)})

    @route("/api/chat/people")
    def people(ident, cfg):
        me = ident["uid"]
        auth = _auth_map()
        allowed = _allowed_dm_set()
        out = []
        pres = _G.get("_presence_summary")

        def online(cid):
            return _is_online("c:" + str(cid))
        if ident["role"] == "admin":
            for cid, nm in sorted(auth.items(), key=lambda x: x[1].lower()):
                out.append({"uid": "c:" + cid, "name": nm, "role": "member", "online": online(cid), "allow_dm": ("c:" + cid) in allowed})
        else:
            if cfg["clients_msg_admin"]:
                out.append({"uid": "admin", "name": _admin_name(), "role": "admin", "online": _is_online("admin")})
            if cfg["allow_client_dm"] and me in allowed:
                for cid, nm in sorted(auth.items(), key=lambda x: x[1].lower()):
                    u = "c:" + cid
                    if u != me and u in allowed:
                        out.append({"uid": u, "name": nm, "role": "member", "online": online(cid)})
        return jsonify({"ok": True, "people": out})

    # ---- messages --------------------------------------------------------
    @route("/api/chat/messages")
    def messages(ident, cfg):
        me = ident["uid"]
        conv = _int(request.args.get("conv"), 0, 0)
        before = _int(request.args.get("before"), 0, 0)
        with _db() as c:
            cv = _my_conv(c, me, conv)
            if not cv:
                return _err("Conversation not found", 404)
            if before:
                rows = c.execute("SELECT * FROM msg WHERE conv_id=? AND id<? ORDER BY id DESC LIMIT ?", (conv, before, PAGE_SIZE + 1)).fetchall()
            else:
                rows = c.execute("SELECT * FROM msg WHERE conv_id=? ORDER BY id DESC LIMIT ?", (conv, PAGE_SIZE + 1)).fetchall()
            peer_read = None
            if cv["kind"] == "dm":
                r = c.execute("SELECT last_read FROM member WHERE conv_id=? AND uid<>?", (conv, me)).fetchone()
                peer_read = r["last_read"] if r else 0
        more = len(rows) > PAGE_SIZE
        rows = list(reversed(rows[:PAGE_SIZE]))
        return jsonify({"ok": True, "messages": [_mjson(r, me) for r in rows], "more": more,
                        "last_read": cv["last_read"], "peer_read": peer_read, "last_id": cv["last_id"]})

    @route("/api/chat/send", methods=("POST",))
    def send(ident, cfg):
        b = _body()
        conv = _int(b.get("conv"), 0, 0)
        text = _clean_text(b.get("body"), MAX_BODY_CHARS)
        ckey = _clean_line(b.get("ckey"), 40)
        if ckey and not all(ch.isalnum() or ch in "-_" for ch in ckey):
            ckey = ""
        if not conv or not text:
            return _err("Empty message")
        if not _rate_ok(ident["uid"]):
            return _err("You are sending too fast, wait a moment", 429)
        res, e = _send(ident, conv, text, ckey)
        if e:
            return _err(e[0], e[1])
        row, members, fresh = res
        if fresh:
            _after_send(row, members, ident)
        return jsonify({"ok": True, "message": _mjson(row, ident["uid"])})

    @route("/api/chat/dm", methods=("POST",))
    def dm(ident, cfg):
        me = ident["uid"]
        other = _clean_line(_body().get("uid"), 60)
        if not other or other == me or not _uid_exists(other):
            return _err("User not found", 404)
        if not _dm_allowed(me, other, cfg):
            return _err("You are not allowed to message this user", 403)
        key = "|".join(sorted([me, other]))
        with _write() as c:
            r = c.execute("SELECT id FROM conv WHERE dm_key=?", (key,)).fetchone()
            if r:
                cid = r["id"]
            else:
                now = time.time()
                cid = c.execute("INSERT INTO conv(kind,title,dm_key,created_by,created_ts,last_ts) VALUES('dm','',?,?,?,?)",
                                (key, me, now, now)).lastrowid
            for u in (me, other):
                c.execute("INSERT OR IGNORE INTO member(conv_id,uid,joined_ts) VALUES(?,?,?)", (cid, u, time.time()))
        _notify([me, other], rev=True)
        lst = [x for x in _conv_list(me, ident["role"]) if x["id"] == cid]
        return jsonify({"ok": True, "conversation": lst[0] if lst else {"id": cid}})

    @route("/api/chat/read", methods=("POST",))
    def read(ident, cfg):
        me = ident["uid"]
        b = _body()
        conv = _int(b.get("conv"), 0, 0)
        upto = _int(b.get("upto"), 0, 0)
        peer = None
        changed = 0
        with _write() as c:
            cv = _my_conv(c, me, conv)
            if not cv:
                return _err("Conversation not found", 404)
            upto = min(upto, cv["last_id"])
            changed = c.execute("UPDATE member SET last_read=? WHERE conv_id=? AND uid=? AND last_read<?", (upto, conv, me, upto)).rowcount
            if cv["kind"] == "dm":
                r = c.execute("SELECT uid FROM member WHERE conv_id=? AND uid<>?", (conv, me)).fetchone()
                peer = r["uid"] if r else None
        if changed:
            if _pollers.get(me, 0) > 1:
                _notify([me], rev=True)           # another open page of the same user refreshes its unread counters
            if peer and _pollers.get(peer, 0) > 0:
                _notify([peer], rev=True)         # "seen" marks
        return jsonify({"ok": True})

    @route("/api/chat/delete", methods=("POST",))
    def delete_msg(ident, cfg):
        me = ident["uid"]
        mid = _int(_body().get("msg"), 0, 0)
        with _write() as c:
            r = c.execute("SELECT m.*, (SELECT 1 FROM member WHERE conv_id=m.conv_id AND uid=?) AS mem FROM msg m WHERE m.id=?", (me, mid)).fetchone()
            if not r or not r["mem"]:
                return _err("Message not found", 404)
            if r["sender"] != me and ident["role"] != "admin":
                return _err("Not allowed", 403)
            c.execute("UPDATE msg SET deleted=1, body='' WHERE id=?", (mid,))
            members = _members_of(r["conv_id"], c)
        _notify(members, rev=True)
        return jsonify({"ok": True})

    @route("/api/chat/mute", methods=("POST",))
    def mute(ident, cfg):
        b = _body()
        with _write() as c:
            n = c.execute("UPDATE member SET muted=? WHERE conv_id=? AND uid=?", (1 if b.get("muted") else 0, _int(b.get("conv"), 0, 0), ident["uid"])).rowcount
        return jsonify({"ok": bool(n)})

    # ---- live delivery ---------------------------------------------------
    def collect(uid, after):
        with _db() as c:
            rows = c.execute("SELECT m.* FROM msg m JOIN member mb ON mb.conv_id=m.conv_id AND mb.uid=? WHERE m.id>? ORDER BY m.id LIMIT ?",
                             (uid, after, POLL_BATCH + 1)).fetchall()
        more = len(rows) > POLL_BATCH
        return rows[:POLL_BATCH], more

    @route("/api/chat/poll")
    def poll(ident, cfg):
        uid = ident["uid"]
        after = _int(request.args.get("after"), 0, 0)
        crev = _int(request.args.get("rev"), -1)
        did = _clean_line(request.args.get("did"), 40)
        try:
            wait = max(0.0, min(POLL_WAIT, float(request.args.get("wait") or POLL_WAIT)))
        except ValueError:
            wait = POLL_WAIT
        with _lock:
            if _pollers.get(uid, 0) >= MAX_POLL_PER_USER:
                return _err("Too many open pages", 429)
            _pollers[uid] = _pollers.get(uid, 0) + 1
            w0 = _wake.get(uid, 0)
            _last_poll[(uid, did)] = time.monotonic()
        try:
            rows, more = collect(uid, after)
            if not rows and _rev.get(uid, 0) == crev and wait > 0:
                deadline = time.monotonic() + wait
                with _lock:
                    cond = _conds.get(uid)
                    if cond is None:
                        cond = _conds[uid] = threading.Condition(_lock)
                    while _wake.get(uid, 0) == w0:
                        rem = deadline - time.monotonic()
                        if rem <= 0:
                            break
                        cond.wait(min(rem, 5.0))
                        _last_poll[(uid, did)] = time.monotonic()
                rows, more = collect(uid, after)
        finally:
            with _lock:
                _pollers[uid] = max(0, _pollers.get(uid, 1) - 1)
                _last_poll[(uid, did)] = time.monotonic()
        msgs = [_mjson(r, uid) for r in rows]
        return jsonify({"ok": True, "messages": msgs, "more": more, "cursor": (msgs[-1]["id"] if msgs else after),
                        "rev": _rev.get(uid, 0)})

    # ---- groups & moderation (admin) -------------------------------------
    def valid_members(raw, limit):
        out = []
        for u in (raw if isinstance(raw, list) else []):
            u = _clean_line(u, 60)
            if u and u != "admin" and u.startswith("c:") and _uid_exists(u) and u not in out:
                out.append(u)
        return out[:limit]

    @route("/api/chat/group/create", methods=("POST",), admin=True)
    def group_create(ident, cfg):
        b = _body()
        title = _clean_line(b.get("title"), 60)
        if not title:
            return _err("Group name is required")
        members = valid_members(b.get("members"), cfg["max_group_members"])
        now = time.time()
        with _write() as c:
            if c.execute("SELECT COUNT(*) AS n FROM conv WHERE kind='group'").fetchone()["n"] >= cfg["max_groups"]:
                return _err("Too many groups")
            cid = c.execute("INSERT INTO conv(kind,title,readonly,created_by,created_ts,last_ts) VALUES('group',?,?,?,?,?)",
                            (title, 1 if b.get("readonly") else 0, "admin", now, now)).lastrowid
            for u in ["admin"] + members:
                c.execute("INSERT OR IGNORE INTO member(conv_id,uid,joined_ts) VALUES(?,?,?)", (cid, u, now))
        _notify(members + ["admin"], rev=True)
        _log("chat_group_create", title, ident)
        return jsonify({"ok": True, "id": cid})

    @route("/api/chat/group/update", methods=("POST",), admin=True)
    def group_update(ident, cfg):
        b = _body()
        conv = _int(b.get("conv"), 0, 0)
        touched = set(["admin"])
        with _write() as c:
            cv = c.execute("SELECT * FROM conv WHERE id=? AND kind='group'", (conv,)).fetchone()
            if not cv:
                return _err("Group not found", 404)
            touched.update(_members_of(conv, c))
            if "title" in b:
                t = _clean_line(b.get("title"), 60)
                if not t:
                    return _err("Group name is required")
                c.execute("UPDATE conv SET title=? WHERE id=?", (t, conv))
            if "readonly" in b:
                c.execute("UPDATE conv SET readonly=? WHERE id=?", (1 if b.get("readonly") else 0, conv))
            cur = set(_members_of(conv, c))
            for u in valid_members(b.get("add"), 1000):
                if u not in cur and len(cur) < cfg["max_group_members"] + 1:
                    c.execute("INSERT OR IGNORE INTO member(conv_id,uid,joined_ts,last_read) VALUES(?,?,?,?)",
                              (conv, u, time.time(), cv["last_id"]))
                    cur.add(u)
                    touched.add(u)
            for u in (b.get("remove") if isinstance(b.get("remove"), list) else []):
                u = _clean_line(u, 60)
                if u and u != "admin":
                    c.execute("DELETE FROM member WHERE conv_id=? AND uid=?", (conv, u))
                    touched.add(u)
        _notify(touched, rev=True)
        _log("chat_group_update", str(conv), ident)
        return jsonify({"ok": True})

    @route("/api/chat/group/members", admin=True)
    def group_members(ident, cfg):
        conv = _int(request.args.get("conv"), 0, 0)
        with _db() as c:
            cv = c.execute("SELECT id,title,readonly FROM conv WHERE id=? AND kind='group'", (conv,)).fetchone()
            if not cv:
                return _err("Group not found", 404)
            mem = [r["uid"] for r in c.execute("SELECT uid FROM member WHERE conv_id=?", (conv,))]
        return jsonify({"ok": True, "title": cv["title"], "readonly": bool(cv["readonly"]), "members": [u for u in mem if u != "admin"]})

    @route("/api/chat/conv/delete", methods=("POST",), admin=True)
    def conv_delete(ident, cfg):
        conv = _int(_body().get("conv"), 0, 0)
        with _write() as c:
            if not c.execute("SELECT 1 FROM conv WHERE id=?", (conv,)).fetchone():
                return _err("Not found", 404)
            members = _members_of(conv, c)
            c.execute("DELETE FROM conv WHERE id=?", (conv,))
        _reclaim()
        _notify(members, rev=True)
        _log("chat_conv_delete", str(conv), ident)
        return jsonify({"ok": True})

    # ---- admin: settings / permissions / stats ---------------------------
    @route("/api/chat/admin/settings", methods=("GET", "POST"), admin=True, always=True)
    def admin_settings(ident, cfg):
        if request.method == "POST":
            b = _body()
            upd = {}
            for k in ("enabled", "allow_client_dm", "clients_msg_admin", "push_preview"):
                if k in b:
                    upd[k] = bool(b[k])
            for k, lo, hi in (("retention_max", 100, 1000000), ("retention_days", 0, 3650), ("db_max_mb", 20, 100000),
                              ("max_groups", 1, 500), ("max_group_members", 2, 1000)):
                if k in b:
                    upd[k] = _int(b[k], CFG_DEFAULTS[k], lo, hi)
            _save_cfg(upd)
            _notify_all()
            _log("chat_settings", json.dumps(upd), ident)
            cfg = _cfg()
        return jsonify({"ok": True, "settings": cfg})

    def _notify_all():
        _notify(live_uids(), rev=True)

    @route("/api/chat/admin/users", admin=True, always=True)
    def admin_users(ident, cfg):
        allowed = _allowed_dm_set()
        return jsonify({"ok": True, "users": [{"uid": "c:" + cid, "name": nm, "allow_dm": ("c:" + cid) in allowed}
                                              for cid, nm in sorted(_auth_map().items(), key=lambda x: x[1].lower())]})

    @route("/api/chat/admin/perm", methods=("POST",), admin=True, always=True)
    def admin_perm(ident, cfg):
        b = _body()
        uid = _clean_line(b.get("uid"), 60)
        if not uid.startswith("c:") or not _uid_exists(uid):
            return _err("User not found", 404)
        with _write() as c:
            c.execute("INSERT INTO perm(uid,allow_dm) VALUES(?,?) ON CONFLICT(uid) DO UPDATE SET allow_dm=excluded.allow_dm",
                      (uid, 1 if b.get("allow_dm") else 0))
        _notify_all()
        _log("chat_perm", "%s=%s" % (_name_of(uid), 1 if b.get("allow_dm") else 0), ident)
        return jsonify({"ok": True})

    @route("/api/chat/admin/stats", admin=True, always=True)
    def admin_stats(ident, cfg):
        with _db() as c:
            n = c.execute("SELECT COUNT(*) AS n FROM msg").fetchone()["n"]
            g = c.execute("SELECT COUNT(*) AS n FROM conv WHERE kind='group'").fetchone()["n"]
            d = c.execute("SELECT COUNT(*) AS n FROM conv WHERE kind='dm'").fetchone()["n"]
            p = c.execute("SELECT COUNT(*) AS n FROM push").fetchone()["n"]
        return jsonify({"ok": True, "messages": n, "groups": g, "dms": d, "db_bytes": _db_bytes(), "push_devices": p,
                        "push_ready": _push_ready(), "push": {"sent": _push_state["sent"], "failed": _push_state["failed"],
                                                               "last": _push_state["last"][-5:]}})

    @route("/api/chat/online")
    def online_list(ident, cfg):
        me = ident["uid"]
        auth = _auth_map()
        allowed = _allowed_dm_set()
        out = []
        if ident["role"] == "admin":
            out = ["c:" + k for k in auth.keys()]
        else:
            if cfg["clients_msg_admin"]:
                out.append("admin")
            if cfg["allow_client_dm"] and me in allowed:
                out += [u for u in ("c:" + k for k in auth.keys()) if u != me and u in allowed]
            # people I already talk to in a direct chat stay visible
            with _db() as c:
                for r in c.execute("SELECT DISTINCT m2.uid FROM member m1 JOIN conv v ON v.id=m1.conv_id AND v.kind='dm' "
                                   "JOIN member m2 ON m2.conv_id=v.id AND m2.uid<>m1.uid WHERE m1.uid=?", (me,)):
                    if r["uid"] not in out:
                        out.append(r["uid"])
        return jsonify({"ok": True, "online": [u for u in out if _is_online(u)]})

    # ---- web push --------------------------------------------------------
    @route("/api/chat/push/subscribe", methods=("POST",))
    def push_subscribe(ident, cfg):
        b = _body()
        sub = b.get("sub") if isinstance(b.get("sub"), dict) else {}
        keys = sub.get("keys") if isinstance(sub.get("keys"), dict) else {}
        ep, p256, auth = sub.get("endpoint"), keys.get("p256dh"), keys.get("auth")
        did = _clean_line(b.get("did"), 40)
        old_ep = b.get("old_endpoint")
        if not did and isinstance(old_ep, str):
            with _db() as c:
                r0 = c.execute("SELECT did FROM push WHERE endpoint=? AND uid=?", (old_ep, ident["uid"])).fetchone()
            did = r0["did"] if r0 else ""
        if not _endpoint_ok(ep) or not _b64ok(p256, 200) or not _b64ok(auth, 64) or not did:
            return _err("Invalid subscription")
        lang = "fa" if b.get("lang") == "fa" else "en"
        with _write() as c:
            c.execute("INSERT INTO push(endpoint,uid,did,p256dh,auth,lang,ts) VALUES(?,?,?,?,?,?,?) "
                      "ON CONFLICT(endpoint) DO UPDATE SET uid=excluded.uid,did=excluded.did,p256dh=excluded.p256dh,auth=excluded.auth,lang=excluded.lang,ts=excluded.ts",
                      (ep, ident["uid"], did, p256, auth, lang, time.time()))
            n = c.execute("SELECT COUNT(*) AS n FROM push").fetchone()["n"]
            if n > MAX_PUSH_SUBS:
                c.execute("DELETE FROM push WHERE endpoint IN (SELECT endpoint FROM push ORDER BY ts LIMIT ?)", (n - MAX_PUSH_SUBS,))
            c.execute("DELETE FROM push WHERE did=? AND uid=? AND endpoint<>?", (did, ident["uid"], ep))
            if isinstance(old_ep, str) and old_ep and old_ep != ep:
                c.execute("DELETE FROM push WHERE endpoint=? AND uid=?", (old_ep, ident["uid"]))
        return jsonify({"ok": True})

    @route("/api/chat/push/unsubscribe", methods=("POST",))
    def push_unsubscribe(ident, cfg):
        did = _clean_line(_body().get("did"), 40)
        if did:
            with _write() as c:
                c.execute("DELETE FROM push WHERE did=? AND uid=?", (did, ident["uid"]))
        return jsonify({"ok": True})

    # ---- static assets + page injection ----------------------------------
    @app.route("/chat/widget.js")
    def chat_widget_js():
        r = Response(WIDGET_JS, mimetype="application/javascript")
        r.headers["Cache-Control"] = "public, max-age=31536000, immutable" if request.args.get("v") == ASSET_VER else "no-cache"
        return r

    @app.route("/chat/widget.css")
    def chat_widget_css():
        r = Response(WIDGET_CSS, mimetype="text/css")
        r.headers["Cache-Control"] = "public, max-age=31536000, immutable" if request.args.get("v") == ASSET_VER else "no-cache"
        return r

    @app.route("/chat/sw.js")
    def chat_sw():
        r = Response(SW_JS, mimetype="application/javascript")
        r.headers["Cache-Control"] = "no-cache"
        r.headers["Service-Worker-Allowed"] = "/chat/"
        return r

    @app.after_request
    def chat_inject(resp):
        try:
            if request.method != "GET" or request.path != "/" or resp.status_code != 200 or resp.mimetype != "text/html":
                return resp
            if resp.direct_passthrough:
                return resp
            ident = _identity()
            if not ident or (not _cfg()["enabled"] and ident["role"] != "admin"):
                return resp
            html = resp.get_data(as_text=True)
            if "data-xchat" in html:
                return resp
            tag = ('<link rel="stylesheet" href="/chat/widget.css?v=%s" data-xchat>'
                   '<script src="/chat/widget.js?v=%s" defer data-xchat></script>' % (ASSET_VER, ASSET_VER))
            i = html.rfind("</body>")
            resp.set_data(html[:i] + tag + html[i:] if i >= 0 else html + tag)
        except Exception as e:
            print("[CHAT] inject failed:", e)
        return resp


def init_chat(app, G):
    """Call once, after the app's helpers (load_settings, get_current_client_id ...) exist."""
    global _app, _G
    _app, _G = app, G
    for need in ("SETTINGS_DIR", "is_logged_in", "get_current_client_id", "get_client_auth", "load_settings"):
        if need not in G:
            raise RuntimeError("chat: host app is missing %s" % need)
    _init_db()
    _install(app)
    global _SW_MERGED
    _SW_MERGED = _merge_into_main_sw()
    try:
        G["PUBLIC_PATHS"].add("/chat/sw.js")       # browsers fetch the service worker without a session
    except Exception:
        pass
    threading.Thread(target=_push_worker, name="chat-push", daemon=True).start()
    threading.Thread(target=_maint_worker, name="chat-maint", daemon=True).start()
    print("[CHAT] messenger ready (/api/chat/*, db: %s)" % _db_path())


# ----------------------------------------------------------------------------
# Widget (injected into the main page for logged-in admin / users)
# ----------------------------------------------------------------------------
WIDGET_CSS = r"""
.xc-hdrbtn{display:inline-flex!important;align-items:center;gap:6px;position:relative}
.xc-hdrbtn .xc-badge{position:absolute;top:-6px;inset-inline-end:-6px;min-width:18px;height:18px;padding:0 5px;border-radius:9px;background:#dc2626;color:#fff;font:700 11px/18px system-ui,sans-serif;text-align:center;box-sizing:border-box}
.xc-fab{position:fixed;inset-inline-end:16px;bottom:calc(16px + env(safe-area-inset-bottom,0px));z-index:99980;width:52px;height:52px;border-radius:50%;border:0;background:var(--accent,#2563eb);color:#fff;font-size:22px;box-shadow:0 6px 18px rgba(0,0,0,.28);cursor:pointer}
.xc-fab .xc-badge{position:absolute;top:-4px;inset-inline-end:-4px;min-width:20px;height:20px;border-radius:10px;background:#dc2626;color:#fff;font:700 11px/20px system-ui,sans-serif;text-align:center;padding:0 5px;box-sizing:border-box}
.xc-ov{position:fixed;inset:0;z-index:99990;background:rgba(15,23,42,.55);display:flex;align-items:center;justify-content:center}
.xc-ov[hidden]{display:none}
.xc-win{position:relative;display:flex;width:min(960px,96vw);height:min(660px,92vh);background:var(--panel,#fff);color:var(--muted,#334155);border:1px solid var(--border-light,#e2e8f0);border-radius:16px;overflow:hidden;box-shadow:0 24px 60px rgba(0,0,0,.35);font:14px/1.45 system-ui,-apple-system,"Segoe UI",Tahoma,sans-serif}
.xc-win *{box-sizing:border-box}
.xc-win [hidden],.xc-ov [hidden]{display:none!important}
.xc-side{width:320px;flex:none;display:flex;flex-direction:column;border-inline-end:1px solid var(--border-light,#e2e8f0);min-height:0}
.xc-main{flex:1;display:flex;flex-direction:column;min-width:0;min-height:0;position:relative}
.xc-sh,.xc-mh{display:flex;align-items:center;gap:6px;padding:10px 12px;border-bottom:1px solid var(--border-light,#e2e8f0);min-height:52px}
.xc-grow{flex:1}
.xc-ib{border:0;background:transparent;color:inherit;font-size:18px;line-height:1;padding:7px 9px;border-radius:10px;cursor:pointer}
.xc-ib:hover{background:var(--surface-alt,#f1f5f9)}
.xc-ib.on{background:var(--surface-alt,#f1f5f9)}
.xc-xonly{display:inline-block}
@media (min-width:761px){#xc-x2{display:none}}
.xc-search{padding:8px 12px}
.xc-search input,.xc-modal input[type=text],.xc-modal input[type=number],.xc-modal select{width:100%;padding:8px 10px;border-radius:10px;border:1px solid var(--border-light,#e2e8f0);background:var(--input-bg,#fff);color:inherit;font:inherit}
.xc-banner{padding:0 12px 8px;font-size:12px;color:var(--muted-2,#64748b)}
.xc-banner button{margin-top:4px}
.xc-btn{border:1px solid var(--border-light,#e2e8f0);background:var(--surface-alt,#f1f5f9);color:inherit;padding:7px 12px;border-radius:10px;cursor:pointer;font:inherit}
.xc-btn.pri{background:var(--accent,#2563eb);border-color:var(--accent,#2563eb);color:#fff}
.xc-btn.dng{color:#dc2626;border-color:#dc2626;background:transparent}
.xc-list{flex:1;overflow-y:auto;min-height:0}
.xc-item{display:flex;gap:10px;align-items:center;padding:10px 12px;cursor:pointer;border-bottom:1px solid var(--border-light,#e2e8f0)}
.xc-item:hover,.xc-item.sel{background:var(--surface-alt,#f1f5f9)}
.xc-av{flex:none;width:42px;height:42px;border-radius:50%;background:var(--accent,#2563eb);color:#fff;display:flex;align-items:center;justify-content:center;font-weight:700;font-size:17px}
.xc-av.g{background:#7c3aed}
.xc-it{flex:1;min-width:0}
.xc-it1{display:flex;gap:6px;align-items:baseline}
.xc-it1 b{flex:1;white-space:nowrap;overflow:hidden;text-overflow:ellipsis;font-weight:600}
.xc-it1 small,.xc-it2 small{color:var(--muted-2,#64748b);font-size:11px;flex:none}
.xc-it2{display:flex;gap:6px;align-items:center}
.xc-it2 span{flex:1;white-space:nowrap;overflow:hidden;text-overflow:ellipsis;color:var(--muted-2,#64748b);font-size:13px}
.xc-un{background:#dc2626;color:#fff;border-radius:10px;min-width:20px;height:20px;padding:0 6px;font:700 11px/20px system-ui,sans-serif;text-align:center;flex:none}
.xc-un.m{background:var(--muted-2,#64748b)}
.xc-mt{display:flex;flex-direction:column;min-width:0}
.xc-mt strong{white-space:nowrap;overflow:hidden;text-overflow:ellipsis}
.xc-mt small{color:var(--muted-2,#64748b);font-size:12px}
.xc-back{display:none}
.xc-msgs{flex:1;overflow-y:auto;padding:12px;display:flex;flex-direction:column;gap:3px;min-height:0;background:var(--surface-alt,#f1f5f9)}
.xc-day{align-self:center;margin:8px 0 4px;padding:2px 10px;border-radius:10px;background:var(--panel,#fff);color:var(--muted-2,#64748b);font-size:11px}
.xc-more{align-self:center;color:var(--muted-2,#64748b);font-size:12px;padding:4px}
.xc-newdiv{align-self:stretch;text-align:center;color:#dc2626;font-size:11px;border-top:1px dashed #dc2626;margin:8px 0 4px;padding-top:2px}
.xc-row{display:flex;max-width:100%}
.xc-row.me{justify-content:flex-end}
.xc-b{position:relative;max-width:78%;padding:6px 10px 4px;border-radius:14px;background:var(--panel,#fff);border:1px solid var(--border-light,#e2e8f0)}
.xc-row.me .xc-b{background:var(--accent,#2563eb);border-color:var(--accent,#2563eb);color:#fff}
.xc-n{font-size:12px;font-weight:700;color:#7c3aed;margin-bottom:1px}
.xc-t{white-space:pre-wrap;overflow-wrap:anywhere;word-break:break-word}
.xc-t.del{font-style:italic;opacity:.65}
.xc-m{display:flex;gap:6px;justify-content:flex-end;align-items:center;font-size:10.5px;opacity:.75;margin-top:1px}
.xc-m a{cursor:pointer;text-decoration:underline}
.xc-m .bad{color:#fecaca;font-weight:700}
.xc-x{position:absolute;top:-8px;inset-inline-end:-6px;display:none;width:20px;height:20px;border-radius:50%;border:0;background:#475569;color:#fff;font-size:11px;cursor:pointer;line-height:20px;padding:0}
.xc-b:hover .xc-x{display:block}
.xc-comp{display:flex;gap:8px;align-items:flex-end;padding:8px 10px calc(8px + env(safe-area-inset-bottom,0px));border-top:1px solid var(--border-light,#e2e8f0);background:var(--panel,#fff)}
.xc-comp textarea{flex:1;resize:none;max-height:130px;min-height:40px;padding:9px 12px;border-radius:14px;border:1px solid var(--border-light,#e2e8f0);background:var(--input-bg,#fff);color:inherit;font:inherit;font-size:16px;line-height:1.35}
.xc-send{flex:none;width:42px;height:42px;border-radius:50%;border:0;background:var(--accent,#2563eb);color:#fff;font-size:18px;cursor:pointer}
.xc-ro{padding:12px;text-align:center;color:var(--muted-2,#64748b);font-size:13px;border-top:1px solid var(--border-light,#e2e8f0)}
.xc-empty{flex:1;display:flex;align-items:center;justify-content:center;color:var(--muted-2,#64748b);text-align:center;padding:20px}
.xc-modal{position:absolute;inset:0;background:rgba(15,23,42,.5);display:flex;align-items:center;justify-content:center;z-index:5;padding:12px}
.xc-modal[hidden]{display:none}
.xc-card{width:min(440px,100%);max-height:100%;overflow:auto;background:var(--panel,#fff);border-radius:14px;padding:14px;border:1px solid var(--border-light,#e2e8f0)}
.xc-card h3{margin:0 0 10px;font-size:16px}
.xc-card label{display:flex;gap:8px;align-items:center;margin:6px 0}
.xc-card .xc-sub{font-size:12px;color:var(--muted-2,#64748b);margin:2px 0 8px}
.xc-pl{max-height:260px;overflow:auto;border:1px solid var(--border-light,#e2e8f0);border-radius:10px;margin:8px 0}
.xc-pl .xc-item{padding:8px 10px}
.xc-dot{display:inline-block;width:9px;height:9px;border-radius:50%;background:#22c55e;box-shadow:0 0 0 2px rgba(34,197,94,.25);margin-inline-start:6px;vertical-align:middle;flex:none}
.xc-acts{display:flex;gap:8px;justify-content:flex-end;margin-top:12px;flex-wrap:wrap}
.xc-toasts{position:fixed;top:calc(12px + env(safe-area-inset-top,0px));inset-inline-end:12px;z-index:99999;display:flex;flex-direction:column;gap:8px;width:min(340px,calc(100vw - 24px))}
.xc-toast{background:var(--panel,#fff);color:var(--muted,#334155);border:1px solid var(--border-light,#e2e8f0);border-inline-start:4px solid var(--accent,#2563eb);border-radius:12px;padding:10px 12px;box-shadow:0 10px 30px rgba(0,0,0,.25);cursor:pointer;font:14px/1.4 system-ui,-apple-system,"Segoe UI",Tahoma,sans-serif}
.xc-toast b{display:block}
.xc-toast span{display:block;white-space:nowrap;overflow:hidden;text-overflow:ellipsis;color:var(--muted-2,#64748b)}
@media (max-width:760px){
  .xc-ov{align-items:stretch}
  .xc-win{width:100%;height:100vh;height:100dvh;border-radius:0;border:0}
  .xc-side{width:100%;border-inline-end:0}
  .xc-main{display:none;width:100%}
  .xc-win.main .xc-side{display:none}
  .xc-win.main .xc-main{display:flex}
  .xc-back{display:inline-block}
  .xc-xonly{display:inline-block}
  .xc-b{max-width:88%}
}
"""

WIDGET_JS = r"""
(function(){
'use strict';
if (window.__elxchat) return;
window.__elxchat = true;

var HDR = {'X-Requested-With': 'elexify-chat', 'Content-Type': 'application/json'};
function $(s, r){ return (r || document).querySelector(s); }
function lang(){ try { return localStorage.getItem('ui-lang') === 'fa' ? 'fa' : 'en'; } catch (e) { return 'en'; } }
function h(tag, cls, text){ var e = document.createElement(tag); if (cls) e.className = cls; if (text != null) e.textContent = text; return e; }

var T = {
 en: {messages:'Messages', new_chat:'New chat', new_group:'New group', settings:'Chat settings', search:'Search…', type_msg:'Write a message…',
  no_chats:'No conversations yet. Tap ＋ to start one.', no_people:'There is nobody you can message yet.', select_chat:'Select a conversation',
  today:'Today', yesterday:'Yesterday', deleted:'This message was deleted', sending:'Sending…', failed:'Not sent', retry:'Retry',
  mute:'Mute', unmute:'Unmute', readonly_note:'Only the admin can write in this group.', cant_post:'You cannot write in this conversation.',
  enable_notif:'Enable notifications', notif_denied:'Notifications are blocked in the browser settings.',
  notif_http:'Alerts appear in this page while it is open. For device notifications use the secure (https) address.',
  group:'Group', members:'members', group_name:'Group name', group_ro:'Only admin can write (announcements)', create:'Create', save:'Save',
  cancel:'Cancel', del_chat:'Delete conversation', del_msg_q:'Delete this message?', del_chat_q:'Delete this conversation and all its messages for everyone?',
  del_group_q:'Delete this group and all its messages?', manage:'Manage group', add_members:'Members', loading:'Loading…', older:'Load older messages',
  new_msgs:'New messages', set_title:'Chat settings', s_enabled:'Messaging enabled', s_dm:'Users may message each other (needs the switch below per user)',
  s_admin:'Users may message the admin', s_preview:'Show message text in device notifications', s_keep:'Messages kept per chat', s_days:'Delete messages older than (days, 0 = never)',
  s_cap:'Maximum database size (MB)', s_users:'Users allowed to message other users', stats:'Messages', db:'Database', push_dev:'Push devices', push_ok:'Web push ready',
  push_no:'Web push not available (install pywebpush / open the app once on HTTPS)', sound:'Notification sound', close:'Close', you:'You', seen:'Seen',
  online:'online', saved:'Saved', err:'Something went wrong', group_new:'New group', people:'People', ro_on:'Announcements only', msg_sent:'Sent'},
 fa: {messages:'پیام‌ها', new_chat:'گفتگوی جدید', new_group:'گروه جدید', settings:'تنظیمات پیام‌رسان', search:'جستجو…', type_msg:'پیام بنویسید…',
  no_chats:'هنوز گفتگویی ندارید. برای شروع روی ＋ بزنید.', no_people:'فعلاً کسی نیست که بتوانید به او پیام بدهید.', select_chat:'یک گفتگو را انتخاب کنید',
  today:'امروز', yesterday:'دیروز', deleted:'این پیام حذف شد', sending:'در حال ارسال…', failed:'ارسال نشد', retry:'تلاش دوباره',
  mute:'بی‌صدا', unmute:'فعال‌سازی صدا', readonly_note:'فقط ادمین می‌تواند در این گروه پیام بنویسد.', cant_post:'شما اجازه نوشتن در این گفتگو را ندارید.',
  enable_notif:'فعال‌سازی اعلان‌ها', notif_denied:'اعلان‌ها در تنظیمات مرورگر مسدود شده‌اند.',
  notif_http:'تا وقتی این صفحه باز است اعلان داخل صفحه نمایش داده می‌شود. برای اعلان روی دستگاه از آدرس امن (https) استفاده کنید.',
  group:'گروه', members:'عضو', group_name:'نام گروه', group_ro:'فقط ادمین بنویسد (اطلاع‌رسانی)', create:'ساخت', save:'ذخیره',
  cancel:'انصراف', del_chat:'حذف گفتگو', del_msg_q:'این پیام حذف شود؟', del_chat_q:'این گفتگو و همه پیام‌هایش برای همه حذف شود؟',
  del_group_q:'این گروه و همه پیام‌هایش حذف شود؟', manage:'مدیریت گروه', add_members:'اعضا', loading:'در حال بارگذاری…', older:'بارگذاری پیام‌های قدیمی‌تر',
  new_msgs:'پیام‌های جدید', set_title:'تنظیمات پیام‌رسان', s_enabled:'پیام‌رسان فعال باشد', s_dm:'کاربران بتوانند به هم پیام بدهند (نیازمند تیک هر کاربر در پایین)',
  s_admin:'کاربران بتوانند به ادمین پیام بدهند', s_preview:'متن پیام در اعلان دستگاه نمایش داده شود', s_keep:'تعداد پیام نگهداری‌شده در هر گفتگو', s_days:'حذف پیام‌های قدیمی‌تر از (روز، ۰ = هرگز)',
  s_cap:'حداکثر حجم دیتابیس (مگابایت)', s_users:'کاربرانی که اجازه پیام دادن به سایر کاربران دارند', stats:'پیام‌ها', db:'دیتابیس', push_dev:'دستگاه‌های پوش', push_ok:'اعلان وب‌پوش آماده است',
  push_no:'وب‌پوش در دسترس نیست (pywebpush نصب نیست / یک بار برنامه را روی HTTPS باز کنید)', sound:'صدای اعلان', close:'بستن', you:'شما', seen:'دیده شد',
  online:'آنلاین', saved:'ذخیره شد', err:'مشکلی پیش آمد', group_new:'گروه جدید', people:'افراد', ro_on:'فقط اطلاع‌رسانی', msg_sent:'ارسال شد'}
};
function t(k){ var L = T[lang()]; return (L && L[k]) || T.en[k] || k; }

var S = {online: {}, me: null, cfg: {}, convs: [], cur: 0, bk: {}, cursor: 0, rev: 0, open: false, push: {ready: false, key: ''}, polling: false, stop: false, q: ''};
var DID = (function(){ try { var d = localStorage.getItem('elxchat-did'); if (!d) { d = Math.random().toString(36).slice(2, 10) + Date.now().toString(36); localStorage.setItem('elxchat-did', d); } return d; } catch (e) { return 'tmp' + Math.random().toString(36).slice(2, 10); } })();
var BASE_TITLE = document.title;
var els = {};

function api(method, path, body){
  var o = {method: method, headers: HDR, credentials: 'same-origin', cache: 'no-store'};
  if (body !== undefined) o.body = JSON.stringify(body);
  return fetch('/api/chat/' + path, o).then(function(r){
    return r.json().catch(function(){ return {ok: false, msg: 'Bad response'}; }).then(function(d){
      if (!r.ok || !d.ok) { var e = new Error(d.msg || t('err')); e.status = r.status; throw e; }
      return d;
    });
  });
}
function rid(){ return Math.random().toString(36).slice(2, 10) + Date.now().toString(36); }
function isAdmin(){ return S.me && S.me.role === 'admin'; }
function conv(id){ for (var i = 0; i < S.convs.length; i++) if (S.convs[i].id === id) return S.convs[i]; return null; }
function bucket(id){ return S.bk[id] || (S.bk[id] = {list: [], more: false, loaded: false, lastRead: 0, peerRead: 0}); }

/* ---------- time ---------- */
function fmtTime(ts){ return new Date(ts * 1000).toLocaleTimeString(lang() === 'fa' ? 'fa-IR' : [], {hour: '2-digit', minute: '2-digit'}); }
function dayKey(ts){ var d = new Date(ts * 1000); return d.getFullYear() + '-' + d.getMonth() + '-' + d.getDate(); }
function dayLabel(ts){
  var now = new Date(), d = new Date(ts * 1000);
  if (dayKey(ts) === dayKey(now.getTime() / 1000)) return t('today');
  if (dayKey(ts) === dayKey(now.getTime() / 1000 - 86400)) return t('yesterday');
  return d.toLocaleDateString(lang() === 'fa' ? 'fa-IR' : [], {year: 'numeric', month: 'short', day: 'numeric'});
}
function shortTime(ts){
  if (!ts) return '';
  return dayKey(ts) === dayKey(Date.now() / 1000) ? fmtTime(ts) : new Date(ts * 1000).toLocaleDateString(lang() === 'fa' ? 'fa-IR' : [], {month: 'short', day: 'numeric'});
}

/* ---------- unread badge / title ---------- */
function unreadTotal(){ var n = 0; S.convs.forEach(function(c){ if (!c.muted) n += c.unread || 0; }); return n; }
function updateBadge(){
  var n = unreadTotal();
  [els.btn, els.fab].forEach(function(b){
    if (!b) return;
    var bd = $('.xc-badge', b);
    if (n > 0) { if (!bd) { bd = h('span', 'xc-badge'); b.appendChild(bd); } bd.textContent = n > 99 ? '99+' : String(n); }
    else if (bd) bd.remove();
  });
  document.title = (n > 0 ? '(' + n + ') ' : '') + BASE_TITLE;
}

/* ---------- sound / toast / system notification ---------- */
var ac = null, lastBeep = 0;
function beep(){
  var now = Date.now();
  if (now - lastBeep < 1500) return;
  lastBeep = now;
  try { if (localStorage.getItem('elxchat-mute') === '1') return; } catch (e) {}
  try {
    ac = ac || new (window.AudioContext || window.webkitAudioContext)();
    if (ac.state === 'suspended') ac.resume();
    var o = ac.createOscillator(), g = ac.createGain(), t0 = ac.currentTime;
    o.connect(g); g.connect(ac.destination); o.type = 'sine';
    o.frequency.setValueAtTime(880, t0); o.frequency.setValueAtTime(660, t0 + 0.12);
    g.gain.setValueAtTime(0.0001, t0); g.gain.exponentialRampToValueAtTime(0.18, t0 + 0.02); g.gain.exponentialRampToValueAtTime(0.0001, t0 + 0.3);
    o.start(t0); o.stop(t0 + 0.32);
  } catch (e) {}
}
function toast(title, text, id){
  if (!els.toasts) return;
  var el = h('div', 'xc-toast'); el.appendChild(h('b', '', title)); el.appendChild(h('span', '', text));
  el.onclick = function(){ el.remove(); openPanel(); openConv(id); };
  els.toasts.appendChild(el);
  while (els.toasts.children.length > 3) els.toasts.firstChild.remove();
  setTimeout(function(){ if (el.parentNode) el.remove(); }, 7000);
}
var regP = null;
function getReg(){
  if (regP) return regP;
  if (!('serviceWorker' in navigator) || !window.isSecureContext) return Promise.resolve(null);
  var main = !!(S.push && S.push.sw === '/call/sw.js');
  if (main) { try { navigator.serviceWorker.getRegistration('/chat/').then(function(r){ if (r && r.scope.indexOf('/chat/') > 0) { r.pushManager.getSubscription().then(function(s){ if (s) s.unsubscribe(); }).catch(function(){}); r.unregister(); } }).catch(function(){}); } catch (x) {} }
  regP = (main ? navigator.serviceWorker.register('/call/sw.js', {scope: '/'}) : navigator.serviceWorker.register('/chat/sw.js', {scope: '/chat/'})).then(function(reg){
    if (reg.active) return reg;
    return new Promise(function(res){
      var w = reg.installing || reg.waiting;
      if (!w) return res(reg);
      w.addEventListener('statechange', function(){ if (w.state === 'activated') res(reg); });
      setTimeout(function(){ res(reg); }, 8000);
    });
  }).catch(function(){ return null; });
  return regP;
}
function sysNotify(title, body, id){
  if (!('Notification' in window) || Notification.permission !== 'granted') return;
  var opts = {body: body, tag: 'elxchat-' + id, renotify: true, icon: '/pwa/icon-192.png', lang: lang(), dir: lang() === 'fa' ? 'rtl' : 'ltr', data: {chat: true, conv: id, url: '/?chat=' + id}};
  getReg().then(function(reg){
    if (reg && reg.showNotification) return reg.showNotification(title, opts);
    var n = new Notification(title, opts);
    n.onclick = function(){ window.focus(); openPanel(); openConv(id); n.close(); };
  }).catch(function(){});
}
function alertNew(m, c){
  var title = c.kind === 'group' ? c.title : m.name;
  var text = (c.kind === 'group' ? m.name + ': ' : '') + m.body;
  beep();
  if (document.visibilityState === 'visible') toast(title, text, c.id);
  if (document.visibilityState !== 'visible' || !document.hasFocus()) sysNotify(title, text, c.id);
}

/* ---------- web push ---------- */
function b64u(s){ s = (s + '===='.slice(s.length % 4)).replace(/-/g, '+').replace(/_/g, '/'); var r = atob(s), a = new Uint8Array(r.length); for (var i = 0; i < r.length; i++) a[i] = r.charCodeAt(i); return a; }
function ensurePush(){
  if (!S.push.ready || !('PushManager' in window) || !('Notification' in window) || Notification.permission !== 'granted') return;
  getReg().then(function(reg){
    if (!reg || !reg.pushManager) return;
    return reg.pushManager.getSubscription().then(function(sub){
      return sub || reg.pushManager.subscribe({userVisibleOnly: true, applicationServerKey: b64u(S.push.key)});
    }).then(function(sub){
      if (sub) return api('POST', 'push/subscribe', {sub: sub.toJSON(), did: DID, lang: lang()});
    });
  }).catch(function(e){ if (window.console) console.warn('[chat] push:', e && e.message); });
}
function askPermission(){
  if (!('Notification' in window)) return;
  Notification.requestPermission().then(function(){ renderBanner(); ensurePush(); getReg(); });
}

/* ---------- list ---------- */
function initial(s){ s = (s || '?').trim(); return s ? Array.from(s)[0].toUpperCase() : '?'; }
function isOn(c){ return c.kind === 'dm' && c.peer && (S.online[c.peer] !== undefined ? S.online[c.peer] : !!c.online); }
function dot(){ var d = h('span', 'xc-dot'); d.title = t('online'); return d; }
function refreshOnline(){
  if (!S.open || document.visibilityState !== 'visible') return;
  api('GET', 'online').then(function(d){
    var m = {}; (d.online || []).forEach(function(u){ m[u] = true; });
    S.convs.forEach(function(c){ if (c.kind === 'dm' && c.peer) { if (!m[c.peer]) m[c.peer] = false; } });
    S.online = m; renderList(); renderHead();
  }).catch(function(){});
}
setInterval(refreshOnline, 30000);
function renderList(){
  var box = els.list; box.textContent = '';
  var q = (S.q || '').toLowerCase();
  var items = S.convs.filter(function(c){ return !q || (c.title || '').toLowerCase().indexOf(q) >= 0; });
  if (!items.length) { box.appendChild(h('div', 'xc-empty', t('no_chats'))); return; }
  items.forEach(function(c){
    var it = h('div', 'xc-item' + (c.id === S.cur ? ' sel' : ''));
    it.appendChild(h('div', 'xc-av' + (c.kind === 'group' ? ' g' : ''), c.kind === 'group' ? '👥' : initial(c.title)));
    var mid = h('div', 'xc-it'), r1 = h('div', 'xc-it1'), r2 = h('div', 'xc-it2');
    var nb = h('b', '', (c.title || '?') + (c.muted ? ' 🔕' : '')); if (isOn(c)) nb.appendChild(dot());
    r1.appendChild(nb);
    r1.appendChild(h('small', '', shortTime(c.last_ts)));
    var pv = '';
    if (c.last) pv = c.last.deleted ? t('deleted') : ((c.last.mine ? t('you') + ': ' : (c.kind === 'group' ? c.last.name + ': ' : '')) + c.last.body.replace(/\s+/g, ' '));
    r2.appendChild(h('span', '', pv));
    if (c.unread > 0) r2.appendChild(h('div', 'xc-un' + (c.muted ? ' m' : ''), c.unread > 99 ? '99+' : String(c.unread)));
    mid.appendChild(r1); mid.appendChild(r2); it.appendChild(mid);
    it.onclick = function(){ openConv(c.id); };
    box.appendChild(it);
  });
}
function sortConvs(){ S.convs.sort(function(a, b){ return (b.last_ts - a.last_ts) || (b.id - a.id); }); }
function refreshList(){
  return api('GET', 'conversations').then(function(d){
    S.convs = d.conversations; S.rev = d.rev;
    if (S.cur && !conv(S.cur)) { S.cur = 0; showMain(false); }
    renderList(); renderHead(); updateBadge();
  });
}

/* ---------- thread ---------- */
function renderHead(){
  var c = conv(S.cur);
  els.empty.hidden = !!c; els.msgs.hidden = !c;
  els.mh.hidden = !c;
  els.comp.hidden = true; els.ro.hidden = true;
  if (!c) return;
  els.mtitle.textContent = c.title || '?'; if (isOn(c)) els.mtitle.appendChild(dot());
  els.msub.textContent = c.kind === 'group' ? (c.members + ' ' + t('members') + (c.readonly ? ' · ' + t('ro_on') : '')) : '';
  els.mute.textContent = c.muted ? '🔕' : '🔔'; els.mute.title = c.muted ? t('unmute') : t('mute');
  els.manage.hidden = !(isAdmin() && c.kind === 'group');
  els.delc.hidden = !isAdmin();
  if (c.can_post) els.comp.hidden = false;
  else { els.ro.hidden = false; els.ro.textContent = c.kind === 'group' && c.readonly ? t('readonly_note') : t('cant_post'); }
}
function renderMsgs(stick, keepFromBottom){
  var c = conv(S.cur); if (!c) return;
  var st = bucket(c.id), box = els.msgs;
  var oldH = box.scrollHeight, oldT = box.scrollTop;
  box.textContent = '';
  if (st.more) { var mo = h('div', 'xc-more', t('older')); mo.style.cursor = 'pointer'; mo.onclick = loadOlder; box.appendChild(mo); }
  var lastDay = '', divDone = false;
  st.list.forEach(function(m){
    var dk = dayKey(m.ts);
    if (dk !== lastDay) { lastDay = dk; box.appendChild(h('div', 'xc-day', dayLabel(m.ts))); }
    if (!divDone && !m.mine && m.id && st.firstUnread && m.id >= st.firstUnread) { divDone = true; box.appendChild(h('div', 'xc-newdiv', t('new_msgs'))); }
    var row = h('div', 'xc-row ' + (m.mine ? 'me' : 'them')), b = h('div', 'xc-b');
    if (!m.mine && c.kind === 'group') b.appendChild(h('div', 'xc-n', m.name));
    b.appendChild(h('div', 'xc-t' + (m.deleted ? ' del' : ''), m.deleted ? t('deleted') : m.body));
    var meta = h('div', 'xc-m');
    if (m.pending) {
      if (m.failed) { meta.appendChild(h('span', 'bad', t('failed'))); var ra = h('a', '', t('retry')); ra.onclick = function(){ m.failed = false; renderMsgs(true); postSend(m); }; meta.appendChild(ra); }
      else meta.appendChild(h('span', '', t('sending')));
    } else {
      meta.appendChild(h('span', '', fmtTime(m.ts)));
      if (m.mine && c.kind === 'dm') meta.appendChild(h('span', '', (st.peerRead >= m.id) ? '✓✓' : '✓'));
    }
    b.appendChild(meta);
    if (!m.pending && !m.deleted && (m.mine || isAdmin())) {
      var x = h('button', 'xc-x', '✕'); x.type = 'button';
      x.onclick = function(){ if (confirm(t('del_msg_q'))) api('POST', 'delete', {msg: m.id}).then(function(){ m.deleted = true; m.body = ''; renderMsgs(false); refreshList(); }).catch(function(e){ alert(e.message); }); };
      b.appendChild(x);
    }
    row.appendChild(b); box.appendChild(row);
  });
  if (stick) box.scrollTop = box.scrollHeight;
  else if (keepFromBottom) box.scrollTop = box.scrollHeight - oldH + oldT;
  else box.scrollTop = oldT;
}
function nearBottom(){ var b = els.msgs; return b.scrollHeight - b.scrollTop - b.clientHeight < 80; }
function sortBucket(st){
  st.list.sort(function(a, b){
    if (!!a.pending !== !!b.pending) return a.pending ? 1 : -1;
    if (a.pending) return a.ts - b.ts;
    return a.id - b.id;
  });
  if (st.list.length > 400) { st.list.splice(0, st.list.length - 400); st.more = true; }
}
function upsert(cid, m){
  var st = bucket(cid), i = -1, k;
  if (m.ckey) for (k = 0; k < st.list.length; k++) if (st.list[k].ckey === m.ckey) { i = k; break; }
  if (i < 0 && m.id) for (k = 0; k < st.list.length; k++) if (st.list[k].id === m.id) { i = k; break; }
  if (i >= 0) st.list[i] = m; else st.list.push(m);
  sortBucket(st);
}
function loadConv(id){
  var st = bucket(id);
  return api('GET', 'messages?conv=' + id).then(function(d){
    st.list = d.messages; st.more = d.more; st.loaded = true; st.lastRead = d.last_read; st.peerRead = d.peer_read || 0;
    var c = conv(id), fu = 0;
    if (c && c.unread > 0) { for (var i = 0; i < d.messages.length; i++) { var m = d.messages[i]; if (!m.mine && m.id > d.last_read) { fu = m.id; break; } } }
    st.firstUnread = fu;
    if (S.cur === id) { renderMsgs(true); markRead(); }
  });
}
function loadOlder(){
  var c = conv(S.cur); if (!c) return;
  var st = bucket(c.id); if (!st.more || st.busy) return;
  var first = 0; for (var i = 0; i < st.list.length; i++) if (st.list[i].id) { first = st.list[i].id; break; }
  if (!first) return;
  st.busy = true;
  api('GET', 'messages?conv=' + c.id + '&before=' + first).then(function(d){
    st.list = d.messages.concat(st.list); st.more = d.more; st.busy = false;
    if (S.cur === c.id) renderMsgs(false, true);
  }).catch(function(){ st.busy = false; });
}
function refreshCurrent(){
  var c = conv(S.cur); if (!c) return Promise.resolve();
  var st = bucket(c.id);
  return api('GET', 'messages?conv=' + c.id).then(function(d){
    var pend = st.list.filter(function(m){ return m.pending; });
    var keepOld = st.list.filter(function(m){ return !m.pending && d.messages.length && m.id < d.messages[0].id; });
    st.list = keepOld.concat(d.messages).concat(pend); st.peerRead = d.peer_read || 0; st.lastRead = d.last_read;
    if (S.cur === c.id) { renderMsgs(nearBottom()); }
  });
}
var readTimer = 0;
function markRead(){
  clearTimeout(readTimer);
  readTimer = setTimeout(function(){
    var c = conv(S.cur); if (!c || !S.open || document.visibilityState !== 'visible') return;
    var st = bucket(c.id), last = 0;
    for (var i = st.list.length - 1; i >= 0; i--) if (st.list[i].id) { last = st.list[i].id; break; }
    if (!last) return;
    if (c.unread) { c.unread = 0; renderList(); updateBadge(); }
    api('POST', 'read', {conv: c.id, upto: last}).catch(function(){});
  }, 500);
}
function showMain(on){ els.win.classList.toggle('main', !!on); }
function openConv(id){
  var c = conv(id);
  if (!c) { refreshList().then(function(){ if (conv(id)) openConv(id); }); return; }
  S.cur = id; showMain(true); renderList(); renderHead();
  var st = bucket(id);
  if (st.loaded) { renderMsgs(true); markRead(); refreshCurrent(); }
  else { els.msgs.textContent = ''; els.msgs.appendChild(h('div', 'xc-more', t('loading'))); loadConv(id).catch(function(e){ alert(e.message); }); }
  if (c.can_post) setTimeout(function(){ try { els.input.focus(); } catch (e) {} }, 50);
}
function addLocal(m){ upsert(m.conv, m); if (S.cur === m.conv) renderMsgs(true); }
function postSend(m){
  api('POST', 'send', {conv: m.conv, body: m.body, ckey: m.ckey}).then(function(d){
    upsert(m.conv, d.message);
    var c = conv(m.conv); if (c) { c.last_ts = d.message.ts; c.last = {id: d.message.id, name: S.me.name, body: d.message.body.slice(0, 140), deleted: false, mine: true, ts: d.message.ts}; sortConvs(); renderList(); }
    if (S.cur === m.conv) renderMsgs(true);
  }).catch(function(e){
    if (e.status && e.status !== 429 && e.status < 500) { var st = bucket(m.conv); st.list = st.list.filter(function(x){ return x !== m; }); if (S.cur === m.conv) renderMsgs(true); alert(e.message); refreshList(); return; }
    m.failed = true; m.err = e.message; if (S.cur === m.conv) renderMsgs(true);
  });
}
function sendNow(){
  var c = conv(S.cur); if (!c || !c.can_post) return;
  var txt = els.input.value.replace(/\s+$/, '');
  if (!txt.trim()) return;
  els.input.value = ''; autosize();
  var m = {id: null, conv: c.id, mine: true, sender: S.me.uid, name: S.me.name, body: txt.slice(0, S.cfg.max_len || 4000), ts: Date.now() / 1000, ckey: rid(), pending: true};
  addLocal(m); postSend(m);
}
function autosize(){ var i = els.input; i.style.height = 'auto'; i.style.height = Math.min(130, i.scrollHeight) + 'px'; }

/* ---------- incoming ---------- */
function onIncoming(m){
  var c = conv(m.conv);
  if (!c) { return refreshList().then(function(){ var c2 = conv(m.conv); if (c2) deliver(m, c2); }); }
  deliver(m, c);
}
function deliver(m, c){
  var st = bucket(c.id);
  if (st.loaded) { var stick = (S.cur === c.id) && nearBottom(); upsert(c.id, m); if (S.cur === c.id && S.open) renderMsgs(stick || m.mine); }
  if (m.id > (c.last ? c.last.id : 0)) {
    c.last_ts = m.ts; c.last = {id: m.id, name: m.name, body: m.body.slice(0, 140), deleted: m.deleted, mine: m.mine, ts: m.ts};
  }
  if (!m.mine) {
    var watching = S.open && S.cur === c.id && document.visibilityState === 'visible' && document.hasFocus();
    if (watching) markRead();
    else { c.unread = (c.unread || 0) + 1; if (!c.muted) alertNew(m, c); }
  }
  sortConvs(); renderList(); updateBadge();
}
function pollLoop(){
  if (S.polling) return; S.polling = true;
  var fails = 0;
  (function loop(){
    if (S.stop) { S.polling = false; return; }
    var ctl = new AbortController(), tm = setTimeout(function(){ ctl.abort(); }, 40000);
    fetch('/api/chat/poll?after=' + S.cursor + '&rev=' + S.rev + '&did=' + encodeURIComponent(DID) + '&wait=25', {credentials: 'same-origin', cache: 'no-store', signal: ctl.signal, headers: {'X-Requested-With': 'elexify-chat'}})
    .then(function(r){ if (r.status === 401 || r.status === 403) { S.stop = true; throw new Error('stop'); } return r.json().then(function(d){ if (!r.ok || !d.ok) { var e = new Error(d.msg || 'poll'); e.status = r.status; throw e; } return d; }); })
    .then(function(d){
      clearTimeout(tm); fails = 0;
      var chain = Promise.resolve();
      d.messages.forEach(function(m){ chain = chain.then(function(){ return onIncoming(m); }); });
      if (d.cursor > S.cursor) S.cursor = d.cursor;
      if (d.rev !== S.rev) { chain = chain.then(function(){ S.rev = d.rev; return refreshList().then(refreshCurrent); }); }
      return chain.then(function(){ setTimeout(loop, d.more ? 0 : 50); });
    })
    .catch(function(e){
      clearTimeout(tm);
      if (S.stop) { S.polling = false; return; }
      fails++; setTimeout(loop, e && e.status === 429 ? 6000 : Math.min(15000, 1500 * fails));
    });
  })();
}

/* ---------- modals ---------- */
function modal(build){
  var m = els.modal; m.textContent = ''; m.hidden = false;
  var card = h('div', 'xc-card'); m.appendChild(card); build(card);
  m.onclick = function(ev){ if (ev.target === m) closeModal(); };
}
function closeModal(){ els.modal.hidden = true; els.modal.textContent = ''; }
function acts(card, items){ var a = h('div', 'xc-acts'); items.forEach(function(i){ var b = h('button', 'xc-btn' + (i.cls ? ' ' + i.cls : ''), i.text); b.type = 'button'; b.onclick = i.fn; a.appendChild(b); }); card.appendChild(a); return a; }
function personRow(p, onClick, withCheck, checked){
  var it = h('div', 'xc-item');
  it.appendChild(h('div', 'xc-av', initial(p.name)));
  var mid = h('div', 'xc-it'), r = h('div', 'xc-it1'), b = h('b', '', p.name);
  if (p.online) b.appendChild(dot());
  r.appendChild(b); mid.appendChild(r); it.appendChild(mid);
  if (withCheck) { var cb = document.createElement('input'); cb.type = 'checkbox'; cb.checked = !!checked; cb.onclick = function(e){ e.stopPropagation(); }; it.appendChild(cb); it._cb = cb; it.onclick = function(){ cb.checked = !cb.checked; }; }
  else it.onclick = onClick;
  return it;
}
function newChat(){
  modal(function(card){
    card.appendChild(h('h3', '', t('new_chat')));
    var list = h('div', 'xc-pl'); list.appendChild(h('div', 'xc-sub', t('loading'))); card.appendChild(list);
    acts(card, [{text: t('close'), fn: closeModal}]);
    api('GET', 'people').then(function(d){
      list.textContent = '';
      if (!d.people.length) list.appendChild(h('div', 'xc-empty', t('no_people')));
      d.people.forEach(function(p){
        list.appendChild(personRow(p, function(){
          api('POST', 'dm', {uid: p.uid}).then(function(r){
            closeModal();
            if (!conv(r.conversation.id)) { S.convs.push(r.conversation); sortConvs(); }
            return refreshList().then(function(){ openConv(r.conversation.id); });
          }).catch(function(e){ alert(e.message); });
        }));
      });
    }).catch(function(e){ list.textContent = e.message; });
  });
}
function groupEditor(existing){
  modal(function(card){
    card.appendChild(h('h3', '', existing ? t('manage') : t('new_group')));
    var name = document.createElement('input'); name.type = 'text'; name.maxLength = 60; name.placeholder = t('group_name'); card.appendChild(name);
    var lab = h('label'), ro = document.createElement('input'); ro.type = 'checkbox'; lab.appendChild(ro); lab.appendChild(h('span', '', t('group_ro'))); card.appendChild(lab);
    card.appendChild(h('div', 'xc-sub', t('add_members')));
    var list = h('div', 'xc-pl'); list.appendChild(h('div', 'xc-sub', t('loading'))); card.appendChild(list);
    var rows = [];
    var a = [{text: t('cancel'), fn: closeModal}];
    if (existing) a.unshift({text: t('del_chat'), cls: 'dng', fn: function(){ if (confirm(t('del_group_q'))) api('POST', 'conv/delete', {conv: existing}).then(function(){ closeModal(); return refreshList(); }).catch(function(e){ alert(e.message); }); }});
    a.push({text: existing ? t('save') : t('create'), cls: 'pri', fn: function(){
      var picked = rows.filter(function(r){ return r.el._cb.checked; }).map(function(r){ return r.uid; });
      var req;
      if (!name.value.trim()) { name.focus(); return; }
      if (existing) {
        var was = rows.filter(function(r){ return r.was; }).map(function(r){ return r.uid; });
        req = api('POST', 'group/update', {conv: existing, title: name.value, readonly: ro.checked,
          add: picked.filter(function(u){ return was.indexOf(u) < 0; }), remove: was.filter(function(u){ return picked.indexOf(u) < 0; })});
      } else req = api('POST', 'group/create', {title: name.value, readonly: ro.checked, members: picked});
      req.then(function(r){ closeModal(); return refreshList().then(function(){ if (!existing && r.id) openConv(r.id); else renderHead(); }); }).catch(function(e){ alert(e.message); });
    }});
    acts(card, a);
    var reqs = [api('GET', 'admin/users')];
    if (existing) reqs.push(api('GET', 'group/members?conv=' + existing));
    Promise.all(reqs).then(function(res){
      var cur = existing ? res[1] : {members: [], title: '', readonly: false};
      name.value = cur.title; ro.checked = cur.readonly;
      list.textContent = '';
      res[0].users.forEach(function(u){
        var was = cur.members.indexOf(u.uid) >= 0, el = personRow(u, null, true, was);
        rows.push({uid: u.uid, el: el, was: was}); list.appendChild(el);
      });
      if (!res[0].users.length) list.appendChild(h('div', 'xc-empty', t('no_people')));
    }).catch(function(e){ list.textContent = e.message; });
  });
}
function numField(card, label, val, min){
  card.appendChild(h('div', 'xc-sub', label));
  var i = document.createElement('input'); i.type = 'number'; i.min = String(min); i.value = val; card.appendChild(i); return i;
}
function chk(card, label, val){ var l = h('label'), c = document.createElement('input'); c.type = 'checkbox'; c.checked = !!val; l.appendChild(c); l.appendChild(h('span', '', label)); card.appendChild(l); return c; }
function adminSettings(){
  modal(function(card){
    card.appendChild(h('h3', '', t('set_title')));
    var body = h('div'); body.appendChild(h('div', 'xc-sub', t('loading'))); card.appendChild(body);
    Promise.all([api('GET', 'admin/settings'), api('GET', 'admin/users'), api('GET', 'admin/stats')]).then(function(r){
      var s = r[0].settings; body.textContent = '';
      var st = r[2];
      body.appendChild(h('div', 'xc-sub', t('stats') + ': ' + st.messages + '  ·  ' + t('db') + ': ' + (st.db_bytes / 1048576).toFixed(1) + ' MB  ·  ' + t('push_dev') + ': ' + st.push_devices));
      body.appendChild(h('div', 'xc-sub', st.push_ready ? '✔ ' + t('push_ok') : '✖ ' + t('push_no')));
      var cE = chk(body, t('s_enabled'), s.enabled), cD = chk(body, t('s_dm'), s.allow_client_dm), cA = chk(body, t('s_admin'), s.clients_msg_admin), cP = chk(body, t('s_preview'), s.push_preview);
      var nK = numField(body, t('s_keep'), s.retention_max, 100), nD = numField(body, t('s_days'), s.retention_days, 0), nC = numField(body, t('s_cap'), s.db_max_mb, 20);
      var snd = chk(body, t('sound'), (function(){ try { return localStorage.getItem('elxchat-mute') !== '1'; } catch (e) { return true; } })());
      body.appendChild(h('div', 'xc-sub', t('s_users')));
      var pl = h('div', 'xc-pl'); body.appendChild(pl);
      r[1].users.forEach(function(u){
        var it = personRow(u, null, true, u.allow_dm);
        it._cb.onclick = function(e){ e.stopPropagation(); api('POST', 'admin/perm', {uid: u.uid, allow_dm: it._cb.checked}).catch(function(er){ alert(er.message); it._cb.checked = !it._cb.checked; }); };
        it.onclick = function(){ it._cb.click(); };
        pl.appendChild(it);
      });
      acts(card, [{text: t('close'), fn: closeModal}, {text: t('save'), cls: 'pri', fn: function(){
        try { localStorage.setItem('elxchat-mute', snd.checked ? '0' : '1'); } catch (e) {}
        api('POST', 'admin/settings', {enabled: cE.checked, allow_client_dm: cD.checked, clients_msg_admin: cA.checked, push_preview: cP.checked,
          retention_max: +nK.value, retention_days: +nD.value, db_max_mb: +nC.value}).then(function(){ closeModal(); refreshList(); }).catch(function(e){ alert(e.message); });
      }}]);
    }).catch(function(e){ body.textContent = e.message; acts(card, [{text: t('close'), fn: closeModal}]); });
  });
}

/* ---------- banner (notification permission) ---------- */
function renderBanner(){
  var b = els.banner; b.textContent = '';
  if (!('Notification' in window) || !window.isSecureContext) { b.appendChild(h('div', '', t('notif_http'))); return; }
  if (Notification.permission === 'default') { var bt = h('button', 'xc-btn pri', t('enable_notif')); bt.type = 'button'; bt.onclick = askPermission; b.appendChild(bt); }
  else if (Notification.permission === 'denied') b.appendChild(h('div', '', t('notif_denied')));
}

/* ---------- build UI ---------- */
function openPanel(){
  if (S.open) return; S.open = true; els.ov.hidden = false; renderBanner(); renderList(); renderHead();
  refreshOnline();
  if (S.cur) markRead();
}
function closePanel(){ S.open = false; els.ov.hidden = true; closeModal(); }
function build(){
  var rtl = lang() === 'fa';
  var anchor = $('#langToggle');
  var btn = h('button', 'btn ghost xc-hdrbtn'); btn.type = 'button'; btn.id = 'xc-hdrbtn'; btn.textContent = '💬'; btn.style.padding = '6px 12px';
  btn.onclick = function(){ S.open ? closePanel() : openPanel(); };
  if (anchor && anchor.parentNode) { anchor.parentNode.insertBefore(btn, anchor); els.btn = btn; }
  else { btn.className = 'xc-fab'; btn.style.padding = ''; document.body.appendChild(btn); els.fab = btn; els.btn = btn; }
  var ov = h('div', 'xc-ov'); ov.hidden = true; ov.dir = rtl ? 'rtl' : 'ltr';
  ov.innerHTML = '<div class="xc-win"><aside class="xc-side"><div class="xc-sh"><strong id="xc-title"></strong><span class="xc-grow"></span>' +
    '<button class="xc-ib" id="xc-new" type="button">＋</button><button class="xc-ib" id="xc-grp" type="button">👥</button><button class="xc-ib" id="xc-set" type="button">⚙</button><button class="xc-ib xc-xonly" id="xc-x" type="button">✕</button></div>' +
    '<div class="xc-search"><input type="text" id="xc-q"></div><div class="xc-banner" id="xc-banner"></div><div class="xc-list" id="xc-list"></div></aside>' +
    '<section class="xc-main"><div class="xc-mh" id="xc-mh"><button class="xc-ib xc-back" id="xc-back" type="button">←</button><div class="xc-mt"><strong id="xc-mtitle"></strong><small id="xc-msub"></small></div><span class="xc-grow"></span>' +
    '<button class="xc-ib" id="xc-mute" type="button"></button><button class="xc-ib" id="xc-manage" type="button">⚙</button><button class="xc-ib" id="xc-delc" type="button">🗑</button><button class="xc-ib" id="xc-x2" type="button">✕</button></div>' +
    '<div class="xc-msgs" id="xc-msgs"></div><div class="xc-empty" id="xc-empty"></div>' +
    '<div class="xc-comp" id="xc-comp"><textarea id="xc-in" rows="1"></textarea><button class="xc-send" id="xc-send" type="button">➤</button></div><div class="xc-ro" id="xc-ro"></div></section>' +
    '<div class="xc-modal" id="xc-modal" hidden></div></div>';
  document.body.appendChild(ov);
  var tw = h('div', 'xc-toasts'); tw.dir = rtl ? 'rtl' : 'ltr'; document.body.appendChild(tw);
  els.ov = ov; els.toasts = tw; els.win = $('.xc-win', ov);
  ['title', 'new', 'grp', 'set', 'x', 'q', 'banner', 'list', 'mh', 'back', 'mtitle', 'msub', 'mute', 'manage', 'delc', 'x2', 'msgs', 'empty', 'comp', 'in', 'send', 'ro', 'modal'].forEach(function(k){ els[k === 'in' ? 'input' : k] = $('#xc-' + k, ov); });
  els.new.title = t('new_chat'); els.grp.title = t('new_group'); els.set.title = t('settings');
  els.grp.hidden = els.set.hidden = !isAdmin();
  els.x.onclick = els.x2.onclick = closePanel;
  els.back.onclick = function(){ showMain(false); };
  els.new.onclick = newChat; els.grp.onclick = function(){ groupEditor(0); }; els.set.onclick = adminSettings;
  els.q.oninput = function(){ S.q = els.q.value; renderList(); };
  els.send.onclick = sendNow;
  els.input.oninput = autosize;
  els.input.onkeydown = function(e){ if (e.key === 'Enter' && !e.shiftKey && !e.isComposing) { e.preventDefault(); sendNow(); } };
  els.msgs.onscroll = function(){ if (els.msgs.scrollTop < 40) loadOlder(); };
  els.mute.onclick = function(){ var c = conv(S.cur); if (!c) return; var v = !c.muted; api('POST', 'mute', {conv: c.id, muted: v}).then(function(){ c.muted = v; renderHead(); renderList(); updateBadge(); }).catch(function(e){ alert(e.message); }); };
  els.manage.onclick = function(){ if (S.cur) groupEditor(S.cur); };
  els.delc.onclick = function(){ var c = conv(S.cur); if (c && confirm(t('del_chat_q'))) api('POST', 'conv/delete', {conv: c.id}).then(function(){ S.cur = 0; showMain(false); return refreshList(); }).catch(function(e){ alert(e.message); }); };
  document.addEventListener('keydown', function(e){ if (e.key === 'Escape' && S.open) { if (!els.modal.hidden) closeModal(); else closePanel(); } });
  document.addEventListener('visibilitychange', function(){ if (document.visibilityState === 'visible') { markRead(); } });
  window.addEventListener('focus', markRead);
  applyStatic();
  // keep the labels in step with the app's language switch
  try { new MutationObserver(function(){ var r = lang() === 'fa'; ov.dir = r ? 'rtl' : 'ltr'; tw.dir = ov.dir; applyStatic(); renderList(); renderHead(); if (S.cur) renderMsgs(false); }).observe(document.documentElement, {attributes: true, attributeFilter: ['lang', 'dir']}); } catch (e) {}
  window.addEventListener('storage', function(e){ if (e.key === 'ui-lang') { ov.dir = lang() === 'fa' ? 'rtl' : 'ltr'; applyStatic(); renderList(); renderHead(); } });
  els.empty.textContent = t('select_chat');
  // logout: stop device notifications for this browser (the next login registers it again)
  document.addEventListener('click', function(e){
    var b = e.target && e.target.closest ? e.target.closest('#mainLogoutBtn, #clientLoginBtn') : null;
    if (!b) return;
    if (b.id === 'clientLoginBtn' && !/logout|خروج/i.test(b.textContent || '')) return;
    S.stop = true;
    try { fetch('/api/chat/push/unsubscribe', {method: 'POST', headers: HDR, body: JSON.stringify({did: DID}), keepalive: true, credentials: 'same-origin'}); } catch (x) {}
  }, true);
  if ('serviceWorker' in navigator) {
    try { navigator.serviceWorker.addEventListener('message', function(e){ if (e.data && e.data.type === 'elxchat-open') { openPanel(); if (e.data.conv) openConv(e.data.conv); } }); navigator.serviceWorker.startMessages && navigator.serviceWorker.startMessages(); } catch (x) {}
  }
}
function applyStatic(){
  els.title.textContent = t('messages'); els.q.placeholder = t('search'); els.input.placeholder = t('type_msg');
  els.empty.textContent = t('select_chat'); els.new.title = t('new_chat'); els.grp.title = t('new_group'); els.set.title = t('settings');
  if (els.btn) els.btn.title = t('messages');
}

/* ---------- start ---------- */
api('GET', 'init').then(function(d){
  S.me = d.me; S.cfg = d.cfg; S.convs = d.conversations; S.cursor = d.cursor; S.rev = d.rev; S.push = d.push || S.push;
  if (!d.enabled && d.me.role !== 'admin') return;
  build(); renderList(); renderHead(); updateBadge();
  if (d.enabled) {
    pollLoop();
    if ('Notification' in window && Notification.permission === 'granted') { getReg(); ensurePush(); }
  }
  var m = /[?&]chat=(\d+)/.exec(location.search);
  if (m) { openPanel(); if (+m[1] > 0) openConv(+m[1]); try { history.replaceState(null, '', location.pathname + location.hash); } catch (e) {} }
}).catch(function(){});
})();
"""

ASSET_VER = hashlib.sha1((WIDGET_JS + WIDGET_CSS + SW_JS).encode("utf-8")).hexdigest()[:10]
