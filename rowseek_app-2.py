"""RowSeek - search a CSV of any size by key, instantly and offline. Standard library only
(pywebview is optional: install it for a native window, otherwise your browser is used).

Run:   python3 rowseek_app.py

Everything lives in one folder, ~/RowSeek: databases/, wallpapers/, state.json (settings,
notes, password hash). The CSV is read in place (never uploaded or copied) and is never changed.
Engine: the CSV is streamed into spill files, a minimal perfect hash is built over the key
column and written as a read-only .bin that is memory-mapped, so a lookup is O(1).
"""
import array, csv, hashlib, json, mmap, os, shutil, struct, sys, tempfile
import io, mimetypes, re, subprocess, threading, time, unicodedata, uuid, webbrowser
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from urllib.parse import urlparse, parse_qs

PORT = 8000
MAX_KEYS = 100_000_000
FILES, SUBS, LAMBDA = 128, 40, 3
PARTS = FILES * SUBS
HEAD = struct.Struct("<8sQQQQ32s")   # magic, keys, disp pos, offsets pos, data pos, sha256
PART = struct.Struct("<QIIQ")        # first slot, keys, buckets, disp index
M64 = (1 << 64) - 1
lock, build_lock = threading.Lock(), threading.Lock()
db, status = None, {"msg": ""}


def data_dir():
    """One visible folder for everything: databases, wallpapers, notes and settings."""
    return os.path.join(os.path.expanduser("~"), "RowSeek")


HERE = data_dir()
os.makedirs(HERE, exist_ok=True)
DB = os.path.join(HERE, "vault.bin")
CFG, NOTE = os.path.join(HERE, "settings.json"), os.path.join(HERE, "notes.txt")


def norm(s):
    return unicodedata.normalize("NFC", s.strip()).lower()


def hashes(key):
    return struct.unpack("<QQQ", hashlib.blake2b(key, digest_size=24).digest())


def slot_for(h, seed, n):
    x = (h ^ (seed * 0x9E3779B97F4A7C15)) & M64
    x = ((x ^ (x >> 30)) * 0xBF58476D1CE4E5B9) & M64
    x = ((x ^ (x >> 27)) * 0x94D049BB133111EB) & M64
    return (x ^ (x >> 31)) % n


def build_part(items):
    """items: [(h1, h2, record)]. Returns (displacements, records in slot order)."""
    n = len(items)
    m = n // LAMBDA + 1
    buckets = [[] for _ in range(m)]
    for it in items:
        buckets[it[0] % m].append(it)
    disp, slots = array.array("i", [0]) * m, [None] * n
    order = sorted(range(m), key=lambda b: -len(buckets[b]))
    free = None
    for b in order:
        group = buckets[b]
        if len(group) > 1:
            for seed in range(1, 2**31 - 1):
                pos = [slot_for(it[1], seed, n) for it in group]
                if len(set(pos)) == len(pos) and all(slots[p] is None for p in pos):
                    break
            else:
                raise ValueError("Could not build the hash")
            disp[b] = seed
            for p, it in zip(pos, group):
                slots[p] = it[2]
        elif group:
            if free is None:
                free = (i for i in range(n) if slots[i] is None)
            p = next(free)
            slots[p], disp[b] = group[0][2], -p - 1
    return disp, slots


OBF_SALT = b"rowseek-obf-v1"


def obf_key(password):
    """32-byte keystream seed for the record blobs, or b'' when no password was given."""
    if not password:
        return b""
    return hashlib.pbkdf2_hmac("sha256", password.encode("utf-8"), OBF_SALT, 50_000, 32)


def xor(chunk, key):
    """XOR a chunk with the repeating key (position independent: each record is sealed alone)."""
    k = (key * ((len(chunk) // len(key)) + 1))[:len(chunk)]
    return (int.from_bytes(chunk, "big") ^ int.from_bytes(k, "big")).to_bytes(len(chunk), "big")


class SpillSet:
    """The 128 temporary partition files, written through memory buffers and opened only
    for the moment of each write, so the build never holds more than a few files open
    (this is what caused [Errno 24] Too many open files on macOS)."""

    def __init__(self, work):
        self.work, self.buf, self.size = work, [bytearray() for _ in range(FILES)], 0

    def path(self, i):
        return os.path.join(self.work, f"s{i}")

    def add(self, i, data):
        self.buf[i] += data
        self.size += len(data)
        if self.size > (96 << 20):
            self.flush()

    def flush(self):
        for i, b in enumerate(self.buf):
            if b:
                with open(self.path(i), "ab") as f:
                    f.write(b)
                self.buf[i] = bytearray()
        self.size = 0

    def __iter__(self):
        self.flush()
        for i in range(FILES):
            yield open(self.path(i), "a+b")


try:   # belt and braces: ask the OS for more file handles
    import resource
    _soft, _hard = resource.getrlimit(resource.RLIMIT_NOFILE)
    for _want in (8192, 4096, 1024):
        try:
            resource.setrlimit(resource.RLIMIT_NOFILE, (_want if _hard == resource.RLIM_INFINITY else min(_want, _hard), _hard))
            break
        except (ValueError, OSError):
            pass
except Exception:
    pass



def build(csv_path, column, work, source, password=None):
    spill = SpillSet(work)
    total = 0
    fsize = os.path.getsize(csv_path)
    with open(csv_path, "rb") as raw, io.TextIOWrapper(raw, encoding="utf-8-sig", newline="") as f:
        rows = csv.reader(f, strict=True)
        header = next(rows)
        col = header.index(column)
        for row in rows:
            if not row:
                continue
            if len(row) != len(header):
                raise ValueError(f"Line {rows.line_num}: wrong number of columns")
            if not row[col].strip():
                raise ValueError(f"Line {rows.line_num}: the key is empty")
            h = hashes(norm(row[col]).encode())
            rec = json.dumps(row, ensure_ascii=False, separators=(",", ":")).encode()
            spill.add(h[0] % FILES, struct.pack("<QQQI", *h, len(rec)) + rec)
            total += 1
            if total > MAX_KEYS:
                raise ValueError("More than 100 million keys")
            if total % 100000 == 0:
                status["msg"] = f"Reading the CSV: {total:,} rows"
                status["pct"] = min(49, int(raw.tell() * 50 / max(1, fsize)))
    if not total:
        raise ValueError("The CSV has no data rows")
    names = ["table", "disp", "offs", "data"]
    obf = obf_key(password)
    out = {k: open(os.path.join(work, k), "w+b") for k in names}
    first = dindex = datapos = 0
    for i, s in enumerate(spill):
        status["msg"] = f"Building the search index: {i * 100 // FILES}%"
        status["pct"] = 50 + i * 49 // FILES
        s.seek(0)
        subs = [[] for _ in range(SUBS)]
        seen = set()
        while head := s.read(28):
            h0, h1, h2, size = struct.unpack("<QQQI", head)
            rec = s.read(size)
            key = norm(json.loads(rec)[col])
            if key in seen:
                raise ValueError(f"Duplicate key: {key}")
            seen.add(key)
            subs[(h0 // FILES) % SUBS].append((h1, h2, rec))
        s.close()
        os.remove(s.name)
        for items in subs:
            disp, slots = build_part(items) if items else (array.array("i"), [])
            out["table"].write(PART.pack(first, len(slots), len(disp), dindex))
            out["disp"].write(disp.tobytes())
            for rec in slots:
                out["offs"].write(struct.pack("<Q", datapos))
                blob = struct.pack("<I", len(rec)) + rec
                if obf:
                    blob = xor(blob, obf)
                out["data"].write(blob)
                datapos += len(blob)
            first += len(slots)
            dindex += len(disp)
    status["msg"] = "Writing the database"
    status["pct"] = 99
    sizes = [out[k].tell() for k in names]
    dpos = HEAD.size + sizes[0]
    opos = dpos + sizes[1]
    sha = hashlib.sha256()
    tmp = os.path.join(work, "new.bin")
    with open(tmp, "wb") as f:
        f.write(bytes(HEAD.size))
        start = struct.pack("<8sQQQQ", b"KVAULT02", total, dpos, opos, opos + sizes[2])
        sha.update(start)
        for k in names:
            out[k].seek(0)
            while chunk := out[k].read(1 << 20):
                sha.update(chunk)
                f.write(chunk)
            out[k].close()
        meta = json.dumps({"head": header, "col": col, "source": source,
                           "created": time.strftime("%d/%m/%Y %H:%M"),
                           "obf": bool(obf)}).encode()
        meta += struct.pack("<I", len(meta))
        sha.update(meta)
        f.write(meta)
        f.seek(0)
        f.write(start + sha.digest())
        f.flush()
        os.fsync(f.fileno())
    return tmp


class Database:
    locked = False

    def __init__(self, path, password=None):
        with open(path, "rb") as f:
            self.m = mmap.mmap(f.fileno(), 0, access=mmap.ACCESS_READ)
        magic, self.n, self.dpos, self.opos, self.data, digest = HEAD.unpack_from(self.m)
        sha = hashlib.sha256(self.m[:40])
        full = len(self.m) < (1 << 28)   # full checksum only for files under 256 MB (fast open for huge ones)
        for i in (range(HEAD.size, len(self.m), 1 << 20) if full else ()):
            sha.update(self.m[i:i + (1 << 20)])
        if magic != b"KVAULT02" or (full and sha.digest() != digest):
            raise ValueError("vault.bin is damaged or has been changed")
        self.size = len(self.m)
        size = struct.unpack("<I", self.m[-4:])[0]
        self.meta = json.loads(self.m[-4 - size:-4])
        self.obf = obf_key(password) if self.meta.get("obf") else b""
        if self.meta.get("obf") and not password:
            raise ValueError("This database needs the password it was built with")

    def record(self, slot):
        off = self.data + struct.unpack_from("<Q", self.m, self.opos + 8 * slot)[0]
        size = struct.unpack_from("<I", self.m, off)[0]
        blob = self.m[off:off + 4 + size]
        if self.obf:
            blob = xor(blob, self.obf)
            size = struct.unpack_from("<I", blob, 0)[0]
        return json.loads(blob[4:4 + size])

    def find(self, key):
        h0, h1, h2 = hashes(norm(key).encode())
        pid = (h0 % FILES) * SUBS + (h0 // FILES) % SUBS
        first, n, m, di = PART.unpack_from(self.m, HEAD.size + pid * PART.size)
        if not n:
            return None
        d = struct.unpack_from("<i", self.m, self.dpos + 4 * (di + h1 % m))[0]
        slot = -d - 1 if d < 0 else slot_for(h2, d, n)
        row = self.record(first + slot)
        return row if norm(row[self.meta["col"]]) == norm(key) else None



PAGE = r"""<!doctype html>
<html lang="en" data-scheme="light" data-plat="win">
<head><meta http-equiv="Content-Security-Policy" content="default-src 'none'; script-src 'unsafe-inline'; style-src 'unsafe-inline'; img-src 'self' data: blob:; font-src data:; connect-src 'self'">
<meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1">
<title>RowSeek</title>
<style>
*{box-sizing:border-box}
html,body{height:100%}
body{margin:0;font:15px/1.45 -apple-system,BlinkMacSystemFont,"Segoe UI",Roboto,Arial,sans-serif;background:var(--bg);color:var(--ink);display:flex;flex-direction:column;height:100dvh;overflow:hidden;-webkit-font-smoothing:antialiased}
button,input,select,textarea{font:inherit;color:inherit}
button{cursor:pointer}
[hidden]{display:none!important}

/* ---------- colour schemes ---------- */
html[data-scheme="light"]{--bg:#e9edf3;--ink:#14181f;--muted:#5e6878;--panel:#ffffff;--field:#ffffff;--border:#cfd6e2;--chrome:#f3f5f9;--head:#e9edf4;--accent:#2563eb;--accent-ink:#ffffff;--ok:#16a34a;--warn:#d97706;--hover:#eef2f9;--sel:#dbe7ff;--shadow:0 10px 30px rgba(15,23,42,.16)}
html[data-scheme="dark"]{--bg:#0c0f14;--ink:#e8ecf3;--muted:#93a0b4;--panel:#141922;--field:#1a212c;--border:#2a3342;--chrome:#11161d;--head:#1a212c;--accent:#3b82f6;--accent-ink:#ffffff;--ok:#22c55e;--warn:#f59e0b;--hover:#1c2431;--sel:#1d3557;--shadow:0 10px 30px rgba(0,0,0,.5)}
html[data-scheme="contrast"]{--bg:#000;--ink:#fff;--muted:#d0d0d0;--panel:#000;--field:#000;--border:#fff;--chrome:#000;--head:#111;--accent:#ffe600;--accent-ink:#000;--ok:#00e676;--warn:#ffb300;--hover:#222;--sel:#333;--shadow:none}
html[data-scheme="sepia"]{--bg:#efe6d4;--ink:#2b2113;--muted:#6b5a42;--panel:#fbf6ea;--field:#fffaf0;--border:#cdbb98;--chrome:#f3ead7;--head:#ebe0c6;--accent:#9a5b13;--accent-ink:#fff;--ok:#3f7d20;--warn:#c26a00;--hover:#f0e5cc;--sel:#ecd9b0;--shadow:0 10px 30px rgba(60,40,10,.18)}
html[data-scheme="ocean"]{--bg:#0b2a3a;--ink:#e6f4fb;--muted:#9cc2d4;--panel:#0f3648;--field:#123f54;--border:#1f5a75;--chrome:#0c2f41;--head:#123f54;--accent:#22c1dc;--accent-ink:#06202b;--ok:#34d399;--warn:#fbbf24;--hover:#154a63;--sel:#1c5a78;--shadow:0 10px 30px rgba(0,0,0,.45)}
:root{--wk:46px}

/* ---------- menu bar ---------- */
.menubar{display:flex;align-items:center;gap:2px;height:38px;padding:0 8px;background:var(--chrome);border-bottom:1px solid var(--border);font-size:14px;user-select:none;position:relative;z-index:40;flex:none}
.mb-item{border:0;background:none;padding:6px 10px;border-radius:6px;font-size:14px;white-space:nowrap}
.mb-item:hover,.mb-item.open{background:var(--hover)}
.mb-app{font-weight:700;display:flex;align-items:center;gap:6px;padding-left:6px}
.mb-app img{width:18px;height:18px}
.mb-spacer{flex:1}
.ctrls{display:flex;gap:4px;align-items:center}
html[data-plat="win"] .ctrls{order:9}
html[data-plat="win"] .mb-app{order:0}
html[data-plat="mac"] .ctrls{order:0;margin:0 10px 0 6px}
html[data-plat="mac"] .mb-app{order:1}
html[data-plat="mac"] .mb-item.after-app{order:2}
.wbtn{width:34px;height:28px;border:1px solid var(--border);background:var(--panel);border-radius:6px;display:grid;place-items:center;padding:0;font-size:14px;line-height:1}
.wbtn:hover{background:var(--hover)}
.wbtn.close:hover{background:#e81123;border-color:#e81123;color:#fff}
html[data-plat="mac"] .wbtn{width:14px;height:14px;border-radius:50%;border:1px solid rgba(0,0,0,.22);font-size:0;padding:0}
html[data-plat="mac"] .wbtn::after{content:"";width:7px;height:7px;opacity:0;background:center/7px no-repeat}
html[data-plat="mac"] #wMin{background:#febc2e}
html[data-plat="mac"] #wMax{background:#28c840}
html[data-plat="mac"] #wClose{background:#ff5f57}
html[data-plat="mac"] .ctrls:hover .wbtn::after{opacity:1}
html[data-plat="mac"] #wMin::after{background-image:url("data:image/svg+xml,%3Csvg xmlns='http://www.w3.org/2000/svg' viewBox='0 0 10 10'%3E%3Cpath d='M1.5 5h7' stroke='%234d0000' stroke-width='1.4' stroke-linecap='round'/%3E%3C/svg%3E")}
html[data-plat="mac"] #wMax::after{background-image:url("data:image/svg+xml,%3Csvg xmlns='http://www.w3.org/2000/svg' viewBox='0 0 10 10'%3E%3Cpath d='M2.5 5h5M5 2.5v5' stroke='%23003600' stroke-width='1.4' stroke-linecap='round'/%3E%3C/svg%3E")}
html[data-plat="mac"] #wClose::after{background-image:url("data:image/svg+xml,%3Csvg xmlns='http://www.w3.org/2000/svg' viewBox='0 0 10 10'%3E%3Cpath d='M2.6 2.6l4.8 4.8M7.4 2.6L2.6 7.4' stroke='%233f0000' stroke-width='1.4' stroke-linecap='round'/%3E%3C/svg%3E")}

/* ---------- menus ---------- */
.menu{position:absolute;top:40px;left:0;min-width:230px;background:var(--panel);border:1px solid var(--border);border-radius:10px;box-shadow:var(--shadow);padding:6px;z-index:60;font-size:14px}
.menu button{display:flex;width:100%;gap:14px;justify-content:space-between;align-items:center;border:0;background:none;padding:7px 10px;border-radius:6px;text-align:left}
.menu button:hover:not(:disabled){background:var(--accent);color:var(--accent-ink)}
.menu button:disabled{opacity:.45;cursor:default}
.menu button span.k{color:var(--muted);font-size:12.5px}
.menu button:hover:not(:disabled) span.k{color:var(--accent-ink);opacity:.85}
.menu hr{border:0;border-top:1px solid var(--border);margin:5px 0}

/* ---------- stage / wallpaper ---------- */
.stage{flex:1;position:relative;overflow:hidden;background-color:#cfd6e0;background-size:cover;background-position:center;background-repeat:no-repeat}
.stage.no-wall{background-image:linear-gradient(180deg,#eef1f6,#d9dfe9)}
html[data-scheme="dark"] .stage.no-wall{background-image:linear-gradient(180deg,#11161f,#0a0d12)}
html[data-scheme="contrast"] .stage.no-wall{background-image:none;background-color:#000}
html[data-scheme="sepia"] .stage.no-wall{background-image:linear-gradient(180deg,#f5eddc,#e3d5b8)}
html[data-scheme="ocean"] .stage.no-wall{background-image:linear-gradient(180deg,#0f3a4f,#07202c)}
.stage.dim::after{content:"";position:absolute;inset:0;background:rgba(0,0,0,.35)}

/* ---------- search card ---------- */
.card{position:absolute;left:50%;top:46%;transform:translate(-50%,-50%);width:min(880px,calc(100% - 40px));background:var(--panel);border:1px solid var(--border);border-radius:16px;box-shadow:var(--shadow);padding:0 26px 22px;z-index:5}
.grip{height:22px;cursor:grab;display:flex;align-items:center;justify-content:center;touch-action:none;user-select:none;border-radius:16px 16px 0 0}
.grip::before{content:"";width:44px;height:5px;border-radius:3px;background:var(--border)}
.grip:active{cursor:grabbing}
.card h1{font-size:30px;font-weight:700;text-align:center;margin:2px 0 18px;letter-spacing:-.2px}
.searchrow{display:flex;gap:8px;align-items:center}
.qwrap{flex:1;position:relative}
#q{width:100%;height:48px;border-radius:24px;border:1.5px solid var(--border);background:var(--search-bg,var(--field));padding:0 20px;font-size:17px;outline:none}
#q:focus{border-color:var(--accent);box-shadow:0 0 0 3px color-mix(in srgb,var(--accent) 25%,transparent)}
#q::placeholder{color:var(--muted);opacity:.85}
.btn{height:48px;padding:0 20px;border-radius:24px;border:1.5px solid var(--border);background:var(--panel);white-space:nowrap}
.btn:hover{background:var(--hover)}
.btn.primary{background:var(--search-btn,var(--accent));border-color:var(--search-btn,var(--accent));color:var(--search-btn-ink,var(--accent-ink));font-weight:600;padding:0 24px}
.btn.primary:hover{filter:brightness(1.07)}
.opts{display:flex;gap:16px;align-items:center;justify-content:center;margin:12px 0 4px;color:var(--muted);font-size:14px;flex-wrap:wrap}
.opts select{height:32px;border-radius:8px;border:1px solid var(--border);background:var(--field);padding:0 8px;color:var(--ink)}
.opts label{display:flex;gap:6px;align-items:center;cursor:pointer;color:var(--ink)}
.state{margin:10px 0 0;min-height:22px;text-align:center;font-size:15px;color:var(--muted)}
.state.hit{color:var(--ok);font-weight:600}
.state.miss{color:var(--ink)}
.state.miss b{font-weight:700}
#out{overflow:auto;max-height:min(52vh,520px);margin-top:8px}
table.grid{border-collapse:collapse;width:100%;text-align:left;font-size:14px}
table.grid th,table.grid td{border:1px solid var(--border);padding:7px 10px;vertical-align:top}
table.grid th{background:var(--head);font-weight:600;position:sticky;top:0;z-index:1}
table.grid th.sort{cursor:pointer;user-select:none;white-space:nowrap}
table.grid th.sort:hover{background:var(--hover)}
table.grid th .ar{font-size:10px;margin-left:4px;opacity:.6}
table.grid tr.click{cursor:pointer}
table.grid tr.sel td{background:var(--sel)}
table.grid.vertical th{width:170px;white-space:nowrap;position:static}
table.grid.vertical{border:0}
table.grid.vertical th,table.grid.vertical td{border:0;border-bottom:1px solid var(--border)}
.pager{display:flex;gap:10px;justify-content:center;align-items:center;margin-top:8px;font-size:13.5px;color:var(--muted)}
.pager button{border:1px solid var(--border);background:var(--panel);border-radius:8px;padding:4px 12px}
.pager button:disabled{opacity:.4;cursor:default}
.resize{position:absolute;right:4px;bottom:4px;width:18px;height:18px;cursor:nwse-resize;touch-action:none;opacity:.55}
.resize::after{content:"";position:absolute;right:3px;bottom:3px;width:10px;height:10px;border-right:2px solid currentColor;border-bottom:2px solid currentColor;border-radius:0 0 3px 0}

/* ---------- bottom pill ---------- */
.pill{position:absolute;left:50%;bottom:14px;transform:translateX(-50%);z-index:6;background:var(--panel);border:1px solid var(--border);border-radius:999px;box-shadow:var(--shadow);padding:6px 16px;font-size:13.5px;display:flex;align-items:center;gap:8px;cursor:pointer;max-width:calc(100% - 24px);white-space:nowrap;overflow:hidden}
.pill .dot{width:10px;height:10px;border-radius:50%;background:var(--ok);flex:none}
.pill.warn .dot{background:var(--warn)}
.pill .fields{display:none;gap:0}
.pill.open .fields{display:flex;flex-wrap:wrap;row-gap:2px}
.pill.open .collapsed{display:none}
.pill .fields span{padding:0 10px;border-left:1px solid var(--border);line-height:1.3}
.pill .fields span:first-child{border-left:0;padding-left:0}
.pill .fields b{font-weight:600}
.pill .fields .lbl{color:var(--muted);font-size:11.5px;display:block;text-transform:uppercase;letter-spacing:.4px}

/* ---------- side panels ---------- */
.panel{position:absolute;top:0;bottom:0;width:360px;max-width:92%;background:var(--panel);border-right:1px solid var(--border);box-shadow:var(--shadow);z-index:20;display:flex;flex-direction:column;transition:transform .22s ease}
.panel.left{left:0;transform:translateX(-102%)}
.panel.left.open{transform:none}
.panel.right{right:0;left:auto;border-right:0;border-left:1px solid var(--border);transform:translateX(102%);transition:transform .22s ease}
.panel.right.open{transform:none}
.panel.hover .panel-inner{transform:translateX(100%);transition:transform .2s ease}
.panel.hover.open .panel-inner{transform:none}
.panel.hover .tab{position:absolute;left:-30px;top:50%;transform:translateY(-50%);width:30px;height:90px;border:1px solid var(--border);border-right:0;border-radius:10px 0 0 10px;background:var(--panel);box-shadow:var(--shadow);display:grid;place-items:center;cursor:pointer;font-size:15px}
.panel-head{display:flex;align-items:center;justify-content:space-between;padding:14px 16px;border-bottom:1px solid var(--border);font-weight:700;font-size:16px;flex:none}
.x{border:0;background:none;font-size:20px;line-height:1;padding:2px 8px;border-radius:6px}
.x:hover{background:var(--hover)}
.panel-body{overflow:auto;padding:14px 16px 20px;flex:1}
.sec{border-top:1px solid var(--border);padding:14px 0 6px}
.sec:first-child{border-top:0;padding-top:0}
.sec h3{margin:0 0 8px;font-size:12px;letter-spacing:.6px;text-transform:uppercase;color:var(--muted);font-weight:700}
.row{display:flex;gap:8px;align-items:center;margin:6px 0;flex-wrap:wrap}
.f{height:34px;border-radius:8px;border:1px solid var(--border);background:var(--field);padding:0 10px;min-width:0;flex:1}
.f.sm{flex:none;width:110px}
.sb{height:34px;border-radius:8px;border:1px solid var(--border);background:var(--panel);padding:0 12px}
.sb:hover{background:var(--hover)}
.sb.p{background:var(--accent);border-color:var(--accent);color:var(--accent-ink)}
.hint{font-size:12.5px;color:var(--muted);margin:4px 0 0}
.swatches{display:flex;gap:8px;flex-wrap:wrap}
.sw{width:46px;height:34px;border-radius:8px;border:2px solid var(--border);padding:0;overflow:hidden;display:flex}
.sw i{flex:1}
.sw.on{border-color:var(--accent);box-shadow:0 0 0 2px color-mix(in srgb,var(--accent) 35%,transparent)}
.cchip{height:30px;border-radius:8px;border:1px solid var(--border);padding:0 12px;font-size:13px;display:inline-flex;align-items:center;gap:6px}
.cchip i{width:14px;height:14px;border-radius:4px;border:1px solid rgba(128,128,128,.4)}
.progress{height:8px;border-radius:4px;background:var(--border);overflow:hidden;margin-top:8px}
.progress i{display:block;height:100%;width:0;background:var(--accent);transition:width .2s}

/* ---------- notes editor ---------- */
.ed-tools{display:flex;gap:4px;flex-wrap:wrap;padding:8px 10px;border-bottom:1px solid var(--border);flex:none}
.tb{min-width:32px;height:30px;border:1px solid var(--border);background:var(--panel);border-radius:6px;padding:0 8px;font-size:13px}
.tb:hover{background:var(--hover)}
.tb.on{background:var(--accent);border-color:var(--accent);color:var(--accent-ink)}
#ed{flex:1;overflow:auto;padding:14px 16px;outline:none;font-size:15px;line-height:1.5;background:var(--field)}
#ed ul,#ed ol{padding-left:22px;margin:6px 0}
.ed-foot{display:flex;gap:6px;padding:8px 10px;border-top:1px solid var(--border);flex:none;align-items:center}
.ed-foot .note-name{flex:1;font-size:12.5px;color:var(--muted);overflow:hidden;white-space:nowrap;text-overflow:ellipsis}

/* ---------- row popup ---------- */
.backdrop{position:absolute;inset:0;background:rgba(0,0,0,.4);z-index:30}
.popup{position:absolute;left:50%;top:50%;transform:translate(-50%,-50%);width:min(860px,94%);max-height:88%;background:var(--panel);border:1px solid var(--border);border-radius:14px;box-shadow:var(--shadow);z-index:35;display:flex;flex-direction:column}
.popup .panel-body[data-grid]{display:grid;grid-template-columns:repeat(5,minmax(0,1fr));gap:1px;background:var(--border);padding:0;border-radius:0 0 14px 14px;overflow:auto}
.cell{background:var(--panel);padding:10px 12px;min-height:62px}
.cell .lbl{font-size:11.5px;color:var(--muted);text-transform:uppercase;letter-spacing:.4px;margin-bottom:3px}
.cell .val{font-size:14px;word-break:break-word;white-space:pre-wrap}

/* ---------- lock ---------- */
.lock{position:absolute;inset:0;z-index:70;background:var(--bg);display:flex;align-items:center;justify-content:center;backdrop-filter:blur(6px)}
.lock form{background:var(--panel);border:1px solid var(--border);border-radius:16px;box-shadow:var(--shadow);padding:26px 28px;width:min(360px,92%);text-align:center}
.lock h2{margin:0 0 4px;font-size:20px}
.lock p{margin:0 0 14px;color:var(--muted);font-size:13.5px}
.lock input{width:100%;height:42px;border-radius:10px;border:1.5px solid var(--border);background:var(--field);padding:0 14px;margin-bottom:10px}
.lock .err{color:#c0392b;font-size:13px;min-height:18px}
html[data-scheme="dark"] .lock .err,html[data-scheme="ocean"] .lock .err{color:#f87171}

/* ---------- toast ---------- */
.toast{position:absolute;left:50%;top:16px;transform:translateX(-50%);background:var(--ink);color:var(--panel);border-radius:10px;padding:8px 16px;font-size:14px;z-index:80;box-shadow:var(--shadow)}


.panel.left{z-index:40}
.panel.right{z-index:40}
#out mark{background:var(--accent);color:var(--accent-ink);border-radius:2px;padding:0 1px}
.tw{min-width:0}
#q{flex:1 1 auto;width:auto;min-width:0}

@media (max-width:640px){
  .card{width:calc(100% - 20px);padding:0 14px 16px}
  .card h1{font-size:24px}
  .searchrow{flex-wrap:wrap}
  #q{min-width:0}
  .opts{gap:10px}
  .panel{width:92%}
}

/* ---------- v18 polish ---------- */
.card{padding:0 28px 24px}
.grip::before{content:"";width:44px;height:5px;border-radius:3px;background:var(--border)}
.card h1{margin:6px 0 20px;font-size:34px;line-height:1.15}
.card h1:focus{outline:none;border-bottom:1px dashed var(--accent);padding-bottom:2px}
.searchrow{gap:10px}
#q{height:54px;font-size:18px;padding:0 24px;border-width:2px;border-color:var(--border);box-shadow:0 1px 3px rgba(0,0,0,.08)}
#q:focus{border-color:var(--search-border,var(--search-btn,var(--accent)));box-shadow:0 3px 12px rgba(0,0,0,.14)}
#q{border-color:var(--search-border,var(--border))}
.btn{transition:background .15s,box-shadow .15s,transform .08s}
.btn.primary{box-shadow:0 2px 8px rgba(0,0,0,.15)}
.btn:active{transform:scale(.97)}
.opts{margin:16px 0 6px}
.state{margin:14px 0 2px;font-size:15.5px}
.state.hit,.state.miss{background:none;border:0;padding:0}
.resize-l{position:absolute;left:0;top:16px;bottom:16px;width:9px;cursor:ew-resize;touch-action:none;opacity:0}
.resize-l:hover{opacity:1;background:linear-gradient(90deg,var(--border) 0 2px,transparent 2px)}
.pill{padding:8px 18px;font-size:14px;cursor:pointer}
.pill .fields span{text-align:center;min-width:96px}
.pill.open .fields{display:flex;flex-wrap:nowrap;gap:0;padding:2px 0}
.pill.open{padding:10px 18px}
.rowpop-actions{display:flex;gap:10px;justify-content:flex-end;padding:12px 14px;border-top:1px solid var(--border);background:var(--panel);border-radius:0 0 14px 14px}
.rowpop-actions .btn{height:38px;border-radius:10px;font-size:14px;padding:0 16px}
tr.sel td{background:var(--sel)!important}
table th.rn,table td.rn{color:var(--muted);text-align:right;width:44px;font-variant-numeric:tabular-nums}
.notetab{position:absolute;left:0;top:50%;transform:translateY(-50%);z-index:14;width:20px;height:96px;border-radius:0 10px 10px 0;background:var(--panel);border:1px solid var(--border);border-left:0;box-shadow:var(--shadow);display:flex;align-items:center;justify-content:center;cursor:pointer;font-size:13px;writing-mode:vertical-rl;padding:0}
.notetab:hover{background:var(--hover)}
.hoverzone{position:absolute;left:0;top:0;bottom:0;width:14px;z-index:13}
.panel.right.hover{transition:transform .16s ease}
#popup .panel-head{padding:12px 14px}
.modal{position:absolute;left:50%;top:50%;transform:translate(-50%,-50%);width:min(460px,92%);background:var(--panel);border:1px solid var(--border);border-radius:14px;box-shadow:var(--shadow);z-index:70;padding:20px 22px;font-size:15px}
.modal h3{margin:0 0 14px;font-size:17px}
.modal .macts{display:flex;gap:10px;justify-content:flex-end;margin-top:16px}
.modal .macts .btn{height:40px;border-radius:10px;font-size:14px;padding:0 18px}
.shapebar{display:flex;gap:8px;margin-top:8px}
.shapebar button{flex:1;height:34px;border:1.5px solid var(--border);background:var(--panel);font-size:12.5px;padding:0;text-align:center;overflow:hidden;line-height:32px}
.shapebar button.on{border-color:var(--accent)}
html[data-bar="pill"] #q,html[data-bar="pill"] .btn{border-radius:27px}
@media (max-width:760px){.searchrow{flex-wrap:wrap}#q{flex:1 1 100%}}
html[data-bar="semi"] #q,html[data-bar="semi"] .btn{border-radius:16px}
html[data-bar="rect"] #q,html[data-bar="rect"] .btn{border-radius:8px}

/* ---------- v15 ---------- */
.card{width:min(1040px,calc(100% - 40px));padding:0 36px 28px}
.card h1{text-align:center;width:100%}
.searchrow{flex-wrap:wrap;justify-content:center;gap:14px}
#q{flex:1 1 100%;height:68px;font-size:22px;border-radius:34px;padding:0 28px 0 66px;
 background-image:url("data:image/svg+xml,%3Csvg xmlns='http://www.w3.org/2000/svg' viewBox='0 0 24 24' fill='none' stroke='%238a94a6' stroke-width='2.2' stroke-linecap='round'%3E%3Ccircle cx='10.5' cy='10.5' r='6.5'/%3E%3Cpath d='M16 16l5 5'/%3E%3C/svg%3E");
 background-repeat:no-repeat;background-position:26px center;background-size:22px}
.searchrow .btn{height:44px}
.lock{background:rgba(0,0,0,.28);backdrop-filter:none}
.stage.locked .card,.stage.locked .pill,.stage.locked .notetab,.stage.locked .hoverzone,.stage.locked .panel,.stage.locked .popup,.stage.locked .backdrop{visibility:hidden}
.modal{z-index:95}
.notetab{left:auto;right:0;border-radius:10px 0 0 10px;border:1px solid var(--border);border-right:0}
.hoverzone{left:auto;right:0;width:8px}
.rowpop-actions{justify-content:center;flex-wrap:wrap}
.rowbar{display:flex;gap:10px;justify-content:center;flex-wrap:wrap;margin:16px 0 2px}
.rowbar .btn{height:40px;border-radius:12px;font-size:14px;padding:0 18px}
.link{border:0;background:none;color:var(--accent);padding:2px 4px;font-size:13px;text-decoration:underline}
.ed-bar{display:flex;gap:6px;padding:8px 10px;border-bottom:1px solid var(--border);flex:none}
#printArea{display:none}
@media print{body>*{display:none!important}body>#printArea{display:block!important}}
</style>
</head>
<body>

<div class="menubar" id="menubar" role="menubar">
  <div class="ctrls">
    <button class="wbtn" id="wMin" title="Minimise" aria-label="Minimise">&#8211;</button>
    <button class="wbtn" id="wMax" title="Zoom" aria-label="Zoom">&#9723;</button>
    <button class="wbtn close" id="wClose" title="Close" aria-label="Close">&#10005;</button>
  </div>
  <button class="mb-item mb-app" data-menu="app" title="RowSeek"><img id="appIcon" alt="">RowSeek</button>
  <button class="mb-item after-app" data-menu="file">File</button>
  <button class="mb-item after-app" data-menu="edit">Edit</button>
  <button class="mb-item after-app" data-menu="view">View</button>
  <button class="mb-item after-app" data-menu="window">Window</button>
  <button class="mb-item after-app" data-menu="wall">Wallpaper</button>
  <button class="mb-item after-app" data-menu="notes">Notes</button>
  <button class="mb-item after-app" data-menu="help">Help</button>
</div>

<div class="stage no-wall" id="stage">
  <div class="card" id="card">
    <div class="resize-l" id="resizeL" title="Drag to resize"></div>
    <div class="grip" id="grip" title="Drag to move"></div>
    <h1 id="biz" contenteditable="plaintext-only" spellcheck="false" title="Click to rename — saved as you type">My Business Name</h1>
    <div class="searchrow">
      <input id="q" placeholder="Search" autocomplete="off" spellcheck="false" aria-label="Search">
      <button class="btn primary" id="bSearch">Search</button>
      <button class="btn" id="bClear">&#10005; Clear</button>
    </div>
    <div class="opts">
      <select id="view" aria-label="Result layout"><option value="h">Horizontal</option><option value="v">Vertical</option></select>
      <label><input type="checkbox" id="all">View whole table</label>
    </div>
    <p class="state" id="state"></p>
    <div id="out"></div>
    <div class="pager" id="pager" hidden><button id="prev">Previous</button><span id="pg"></span><button id="next">Next</button></div>
    <div class="resize" id="resize" title="Drag to resize"></div>
  </div>

  <div class="pill" id="pill" title="Database status — click to expand"><span class="dot"></span><span class="collapsed" id="pillShort"></span><span class="fields" id="pillFields"></span></div>

  <aside class="panel left" aria-label="Settings" data-panel="settings">
    <div class="panel-head">Settings <button class="x" data-close="settings" title="Close">&#10005;</button></div>
    <div class="panel-body">
      <div class="sec">
        <h3>Business name</h3>
        <div class="row"><input class="f" id="sName" placeholder="Shown at the top of the search card" maxlength="60"></div>
        <p class="hint">Shown at the top of the search card as you type — no need to save first. Click the heading on the card to edit it too.</p>
        <div class="row" style="margin-top:8px;gap:8px;align-items:center;flex-wrap:wrap">
          <label class="cchip" style="gap:6px">Size <select class="f" id="bizSize" style="flex:none;width:84px"><option value="26">Small</option><option value="34" selected>Normal</option><option value="44">Large</option><option value="56">Huge</option></select></label>
          <label class="cchip" style="gap:6px">Colour <input type="color" id="bizColour" value="#14181f" style="width:28px;height:24px;border:0;background:none;padding:0"></label>
          <button class="sb" id="bizReset">Default</button>
        </div>
      </div>
      <div class="sec">
        <h3>Appearance</h3>
        <p class="hint" style="margin:0 0 6px">Colour scheme (changes the whole app):</p>
        <div class="swatches" id="schemes"></div>
        <p class="hint" style="margin:12px 0 6px">Search bar colour &amp; shape:</p>
        <div class="swatches" id="barColours"></div>
        <div class="shapebar" id="barShape"><button data-s="pill" class="on">Pill</button><button data-s="semi">Semi-oval</button><button data-s="rect">Square</button></div>
        <div class="row"><label class="cchip">Custom <input type="color" id="barCustom" value="#2563eb" style="width:28px;height:22px;border:0;background:none;padding:0"></label><button class="sb" id="barReset">Default</button></div>
      </div>
      <div class="sec">
        <h3>Wallpaper</h3>
        <div class="swatches" id="wallColours"></div>
        <div class="row"><button class="sb" id="wChoose">Choose image…</button><button class="sb" id="wRemove">Remove</button></div>
        <div class="row"><button class="sb" id="wFolder">Choose folder…</button><span class="hint" id="wFolderName" style="margin:0">no folder selected</span></div>
        <label class="row" style="margin-top:8px"><input type="checkbox" id="wRotate"> Rotate wallpapers in folder</label>
        <div class="row">Every <select class="f sm" id="wEvery"><option value="1">1 min</option><option value="5">5 min</option><option value="10" selected>10 min</option><option value="30">30 min</option><option value="60">60 min</option></select></div>
        <input type="file" id="wFile" accept="image/*" hidden>
        <input type="file" id="wDir" webkitdirectory multiple hidden>
        <p class="hint">Image under 20 MB. The wallpaper sits behind the search card and never leaves this computer. The sample photo is the Auckland harbour at night.</p>
      </div>
      <div class="sec">
        <h3>New CSV</h3>
        <div class="row"><button class="sb" id="csvChoose">Choose CSV…</button><span class="hint" id="csvName" style="margin:0">none chosen</span></div>
        <div class="row" id="colRow" hidden><select class="f" id="colSel"></select><button class="sb p" id="build">Build database</button></div>
        <div class="progress" id="prog" hidden><i></i></div>
        <p class="hint" id="csvHint">Pick a CSV, then choose the column to search by. Every value in it must be different.</p>
        <input type="file" id="csvFile" accept=".csv,text/csv" hidden>
      </div>
      <div class="sec">
        <h3>Lock</h3>
        <label class="row"><input type="checkbox" id="autoLock" checked> Lock after 10 minutes idle</label>
        <div class="row"><button class="sb" id="bLockNow">Lock now</button></div>
        <p class="hint">Demo password: <b>keyvault</b>. In the real app the password is chosen when the database is built, and it can be changed in Settings — so a forgotten password has an answer even though the lock screen itself has none.</p>
      </div>
    </div>
  </aside>

  <aside class="panel right" aria-label="Notes" data-panel="notes">
    <div class="panel-head">Notes <button class="x" data-close="notes" title="Close">&#10005;</button></div>
    <div class="ed-tools" id="edTools">
      <button class="tb" data-cmd="bold" title="Bold"><b>B</b></button>
      <button class="tb" data-cmd="italic" title="Italic"><i>I</i></button>
      <button class="tb" data-cmd="underline" title="Underline"><u>U</u></button>
      <select class="tb" id="edSize" title="Text size"><option value="2">Small</option><option value="3" selected>Normal</option><option value="4">Large</option><option value="5">X-Large</option></select>
      <button class="tb" data-cmd="insertUnorderedList" title="Bullet list">&#8226; List</button>
      <button class="tb" data-cmd="insertOrderedList" title="Numbered list">1. List</button>
    </div>
    <div class="ed-bar"><select class="f" id="edList" title="All your notes"></select><button class="sb" id="edDel">Delete</button></div><div class="ed-bar"><input class="f" id="edTitle" placeholder="Note title" maxlength="40"></div><div id="ed" contenteditable="true" spellcheck="true" aria-label="Note text"></div>
    <div class="ed-foot">
      <span class="note-name" id="edName">Untitled note</span>
      <button class="sb" id="edNew">New</button>
      <button class="sb p" id="edSave">Save</button>
    </div>
  </aside>

  <div class="hoverzone" id="hoverzone" title="Notes — hover"></div>
  <div class="notetab" id="notetab" title="Notes — hover or click">Notes</div>
  <div class="modal" id="modal" hidden><h3 id="mTitle"></h3><p id="mText" style="margin:0;color:var(--muted)"></p><div class="macts" id="mActs"></div></div>
  <div class="backdrop" id="backdrop" hidden></div>
  <div class="popup" id="popup" hidden>
    <div class="panel-head"><span id="popTitle">Record</span> <button class="x" id="popClose" title="Close">&#10005;</button></div>
    <div class="panel-body" data-grid id="popGrid"></div>
    <div class="rowpop-actions">
      <button class="btn" id="popCopy">Copy row</button>
      <button class="btn" id="popPrint">Print</button>
      <button class="btn" id="popNote">+ Note</button>
      <button class="btn" id="popDelete">Delete row</button>
      <button class="btn primary" id="popClose2">Close</button>
    </div>
  </div>

  <div class="lock" id="lock" hidden>
    <form id="lockForm" autocomplete="off">
      <h2>Locked</h2>
      <p>Enter the password to unlock RowSeek</p>
      <input type="password" id="lockPw" placeholder="Password">
      <button class="btn primary" style="width:100%" type="submit">Unlock</button>
      <div class="err" id="lockErr"></div>
    </form>
  </div>
</div>

<script>window.__STATE__ = __RS_STATE__ || {};</script>
<script>
"use strict";
const ICON = "data:image/svg+xml,%3Csvg%20xmlns%3D%22http%3A%2F%2Fwww.w3.org%2F2000%2Fsvg%22%20viewBox%3D%220%200%2064%2064%22%20width%3D%2264%22%20height%3D%2264%22%3E%20%3Cdefs%3E%20%3ClinearGradient%20id%3D%22g%22%20x1%3D%220%22%20y1%3D%220%22%20x2%3D%220%22%20y2%3D%221%22%3E%20%3Cstop%20offset%3D%220%22%20stop-color%3D%22%232f6fec%22%2F%3E%20%3Cstop%20offset%3D%221%22%20stop-color%3D%22%231741a6%22%2F%3E%20%3C%2FlinearGradient%3E%20%3ClinearGradient%20id%3D%22s%22%20x1%3D%220%22%20y1%3D%220%22%20x2%3D%221%22%20y2%3D%221%22%3E%20%3Cstop%20offset%3D%220%22%20stop-color%3D%22%23ffffff%22%2F%3E%20%3Cstop%20offset%3D%221%22%20stop-color%3D%22%23dbe6ff%22%2F%3E%20%3C%2FlinearGradient%3E%20%3C%2Fdefs%3E%20%3Crect%20x%3D%222%22%20y%3D%222%22%20width%3D%2260%22%20height%3D%2260%22%20rx%3D%2215%22%20fill%3D%22url%28%23g%29%22%2F%3E%20%3Crect%20x%3D%222%22%20y%3D%222%22%20width%3D%2260%22%20height%3D%2260%22%20rx%3D%2215%22%20fill%3D%22none%22%20stroke%3D%22%23ffffff%22%20stroke-opacity%3D%22.22%22%2F%3E%20%3C%21--%20spreadsheet%20sheet%20with%20a%20marked%20row%20--%3E%20%3Crect%20x%3D%2211%22%20y%3D%2212%22%20width%3D%2234%22%20height%3D%2240%22%20rx%3D%225%22%20fill%3D%22url%28%23s%29%22%2F%3E%20%3Cpath%20d%3D%22M11%2024h34M11%2036h34M24%2012v40%22%20stroke%3D%22%235b7fd6%22%20stroke-opacity%3D%22.55%22%20stroke-width%3D%221.6%22%2F%3E%20%3Crect%20x%3D%2224%22%20y%3D%2236%22%20width%3D%2221%22%20height%3D%2212%22%20fill%3D%22%232f6fec%22%20fill-opacity%3D%22.85%22%2F%3E%20%3Cpath%20d%3D%22M11%2024h34%22%20stroke%3D%22%231f4fb8%22%20stroke-opacity%3D%22.7%22%20stroke-width%3D%221.6%22%2F%3E%20%3C%21--%20magnifier%20--%3E%20%3Ccircle%20cx%3D%2241%22%20cy%3D%2240%22%20r%3D%2211%22%20fill%3D%22%23ffffff%22%20fill-opacity%3D%22.92%22%20stroke%3D%22%231741a6%22%20stroke-width%3D%223.2%22%2F%3E%20%3Cpath%20d%3D%22M49.2%2048.2%20L58.4%2057.4%22%20stroke%3D%22%231741a6%22%20stroke-width%3D%225%22%20stroke-linecap%3D%22round%22%2F%3E%20%3Cpath%20d%3D%22M36.5%2040h9%22%20stroke%3D%22%231741a6%22%20stroke-width%3D%223%22%20stroke-linecap%3D%22round%22%2F%3E%20%3C%2Fsvg%3E";
const WALLPAPER = "data:image/jpeg;base64,/9j/4AAQSkZJRgABAQAAAQABAAD/2wBDAAoHBwgHBgoICAgLCgoLDhgQDg0NDh0VFhEYIx8lJCIfIiEmKzcvJik0KSEiMEExNDk7Pj4+JS5ESUM8SDc9Pjv/2wBDAQoLCw4NDhwQEBw7KCIoOzs7Ozs7Ozs7Ozs7Ozs7Ozs7Ozs7Ozs7Ozs7Ozs7Ozs7Ozs7Ozs7Ozs7Ozs7Ozs7Ozv/wAARCAKMBQADASIAAhEBAxEB/8QAHAAAAgMBAQEBAAAAAAAAAAAAAAMBAgQFBgcI/8QAVBAAAgIBAwEEBgQMAgcFBwIHAQIAAxEEEiExBRNBUQYiYXGBkRQyodEHFSNCUlNVkpOxwdIWQxckM2Jy4fBEVGOC8TQ2c3SUorI1N2SDRcIlJ7P/xAAZAQEBAQEBAQAAAAAAAAAAAAAAAQIDBAX/xAAoEQEBAQACAQQCAwEAAwEBAAAAARECEiEDEzFRQVIiYaFxBDKBkTP/2gAMAwEAAhEDEQA/APXZkgwxDE8L1LAyQZWRmFNBlsxQMsCZAwGWDRW6WBhTN0kNKAyZAwNJDRWZO6FNDScxYMkGVDMyCZUmQTAtukbosmRmUM3Q3ReZOYFy0jdKyAYU0Njxk74uGZEPV4xWmdTGqYD1aXDRAMsGxCNAaWDRAaXDQhwaXBiA0kNAduhuit0N0uhm6G4RW72wzKGkgysqDJ3SaJBlgZTIk7oDOJIiw0sGlTDBzJ90oDJzKziYQBk4lRYGWzzF45lwMzUqUcyDgyxBxFsDFIgrKMuRL8+JgDI0x2IQYl0xOkawYiyjI4l0YN2JUvG20MD04iXpccSypYCQevMgbR0EBU3jJ7sjwl7J1SDLAyVrJwDLGsjgCS1ZxSr4mit5kwQQJYORMa3jcGl1aY0sPjHK8JjTmSDFK0uDLqYvmDdJAMCZWVMgHmScYlXld/HMmtYnusnIkmsY6S6txLjBE1rNYfoibicdfCMXSoB0mnbKniXtUyEdyAeIBMGMwesCMx2Xqr4czNfVQ5yy5PnHPnGIhhiWcql4xiOir35HSPTTVDjEsRIBIm+9rE9PjPw0JXWCDjpHb1xiYw5lw2Zm2tziLqa7OqiUr0dI/N5jhzLhcyd7DpKhakHSMAEgIZbEnarOMRJhIJjVxYYliARE7+ZIeESagRzMt+hVhleDNgMhjNTlYl4yuHZU1bEEdJUDM69io3UTK2mXOQJ6ePq78vLy9Hz4ZNvGZGJs7pduIk0kH2Tc5xi+nYViTtMbXUGbniavoykRfUkOPp2sG3iGJqavacYizWDyInPS+nYTiTtlipHUSJvXPMRiGJMmEVxJxiSBDECMQkwgRiTiGIQDmEmHMGKmEkyIXESZdaXY8CSdPYPCTY11pcnpACXCAx2JxqkI4U5ga8dJnvG/bpUkKDJOB4yAw847E4LFBDuifCG9R4y4vB8Zi8rHScJUCiMTTBvrdId+MYzD6QMdZzvOtzhGmzTU2KBt6DGZajTV1LtC5z4mZRqceMsdaAvXEx25NzjxaW02mJyUGYxLEqXCnicq7tBQPrAzKe0q/wBL3xnKpvGPSJqEYdRFX6pMYzPPntRQPryg14sbAJA8zL05Hbi6rXqzYwOJQkEzB9KQc7pcatD48RlNjaDGqZz11a54MYNQT44mLK1K6G9cc4nJ1qd8xIXrHd4xPJl12nkiSeGr5RodP3dY4nSqCgYmRXwIwW48Zi/LUjVkLKvscYIiO+9sgvIuK36VHU4xmZfo2zpxNLWyrWAjEbTCO5LN6xyJqFANeDFqwBzG9+AI8q5Wt7P3XBsnpMGqst0zY2AL4Gd61w3M52tr72srOnG/bnYz6XUG1ME9JvobeMHpOTSqKwxwfEToVHGMHrJzi8a6NaDHWOwMYiKmGOsYXOZwdVtgMz36ZSMgcx+7iVL+EmjD3bA8jMk18Z6TWRmUcerKrMAQY1LPCUxmBXbyYGpSDJbGMiZUcg4je8HiZByoSuYZmsRaErmGYxE5k5lZEYGAyQZQGSDJimgy2YtTLyAzDMISiwMndK5hmQMBgTKZxIJlXVjz0keMgGTnmBOIDiAgRmEGYSJMLqcyRKyM4g0wRitEbpYNBWgNJ3TOLJYPIh4aXDTOGlg8DQHk74gNANA0b4b4ndJzAbvhvic+2TmA3fDfF5hmA3fDfFZxI3cwHh5cPMwaWDwNIeXDzKHlw8uo0hpcNMweMDy6lh4MsDEhpYNNaxYbmBxF7pO72y6zgIEjEnMCZGkQJhmVhQQD4SprB8JeTiAg0rnpKmkeU1Yht9kYayivHMttB8I/b7JGwDwg1jevHhMzjBnTasGIfTDOZGpWVY1WxxLrpyDnPEf3Ckc+EGlB8S6v7ZV6iOkz94QcGBuDyDbiZRbIayVMPa4RLWjMSzxeeYVsrvw3smlbQZy1fBjltIgx0d8qW5mYXZWAtzKzh5fBkE++L3Zk7+IVV85yIskNweDLu2YpsY56yoqy4lSsNxEN2ZUSF4k9JAfEncrCVF1eOWyYycHiAtxJYutwsEneDMIu9st3vlM4utZcShcZmbvWkd6ZcNPY8wDRO/MkNKjSr5gzzPvhvlVLvF7zmQziL3jOJuOdPHIzJx5iVQ8DmSWwfKXUxV0w2RG12cYimswOZVbR1zL8p8H2EFZnziUtuz0MorFgeczXFORpIMBUGYeESGIk98QJvzPhzyX5aX0wx6vWIZGXgiA16gYYnMsblbowOZZys+UvDjVAjN9UZkip/wBEzVQRtGI1nULJfVJ6UYVpsY4Cxj6O1EDYB90htSyHII90t+MV28mO/I9vjCMScSrXozZXEslit4Tp2c/bGPZAiXVlz1El2XHhM31G56StdW4jPAjFoAcbWB9sWbl4HjAOoB55mLzrc9OOnRSAcHmaHrQVngYxPPjtA1Wbd5xNFnajLSctnImLLW9hOp1dFFh2KCT4mI/GK+PWcq+w2WFg2SfAxJds89Z3nHw4Xk7w16+LSlmpUjO/E4bWspBEpZqGbxk6L7jrjUNgtvziTVqNx9Y4nC+k7D1l/p4C4xNdGfcjt26nZ7or6dnpOUe0C67TjESNTg8GOi+59O2NdjqZddaMdZwxfmSLsHgydIvuOy+uwJjv7RODyfnMrWbhxxMdjkcGXjwjPL1K1/TiQQTAXnrmcxnwesqt7A48J06uXaui2pIbkyRqyB1mAv4wyesmLrofSmPjG16ph+dOULCJYXESXi1OTuJqvbiaa9Tnxnn01BEdXqiG6zleLrx5vSpcCBzHq+fGcOnW8TdTqw2OZwvF3nLXUUy2MCZVuB8ZfvvCc7HSU7JhvOIk2gCUN4Ek4r2OZ8Sne5mSzVCKOqwcianFns6JfEN8551eZX6UY6nZ0WcY6xL8zINVz1lxdulxNItrwSw6y1FzY5jGKtxEOAhOJc0dKm7BHM0pZuPWcFb3B6zXptSS+CZy5cG+PJ2GIAii/PWK76VDgnInLHTT2uAHMS9+7gSGw0VjaekshpysRzIuY7cxJs9bkyLNR6hEvVm8ijqDu8pI1HgTM2cknMo5zN9Ix2pgMnMWGk5kxrV8wlMycxhq46SZUGTmMNTiWA5lRLCTFXHEnMoDCZxdXBhmV5hkxgtmSDKdYDiMNNB8IYlQZO6MFgJOJAMnMCRzIMMwzIokeMMwEIngiRjEhjANKqCfOG6HWDDAyINTukhjF5k5kDQxk74oGWgNDyweIzLAyEO3yd0SDJzBh26SGigcywgM3Q3ZisyQTAbmGZTJhmBfMMymYAyqYGkh4rMnMiNCvGK8yqYwNA1B5YPMwfEuHl1GgNJzEq0uGjTDQZOYrdJDTWphkgyu6Ruk1MXBkgxW6WBl0w4SRFhpcNLGLE4kScyciVESCBLdZGICyoMkcS2IYka1RhmZbqc5I6zYRKMkLK5bZTrKGybLqs54mJ6yCZG1S8A4MU2RIDYlxNaMiWDTOGlt0uJp+/2yy2cTPukhow1qD+2T3ky7zJDmXE1oLypeJ3w3yyJaaCJDARRsxDvpcNWzJzF94IC0Z5lxnTesqwErvHgZDZ85cTVWHiDKG/a2JSxGPIaIdDj63M1OMTW5b1bjMnficxbsNjymj6WoALYx7IvEnJsFknvR5zKbA+CpwJRnychsCTqutvfASragec5tmpZGIz8ZnfUk+M1OFZvN1XuGevWZnvYORjpOa2rYHrL16rqS3M3ODHd16tcFUBhNbWh6wwnmU1ObDuPAjz2m4wqnjzi+n9LPUjoPrAuQf5xDa0KeuJy9RqMvvz1iGuyOpnScHK+o6tvaWMgSqdpFSMTkd7nrLK/M30jn7ld5Ndu6jAkNqM55nIW4r4xg1JAk6tTk6GGI3YOJHeOMHmJq7RPdBTjiVbXZ8BJla2N+n1xr9VukedeMfWnCbUEmVOoOJOmnfHR1GsLHhsTG+qcnAMyNZk5zFtZ7Z0nFz5cm5daynk8eMavaG08MfdOO1hlO9OJrrGO9d9+1E/NzFntQ56zh94TDvD5ydIvuV2fxk2c7oN2izeM4veHzlhYZOkX3K6Laxic5gdYxGC05rWGU70zXWM9q6B1Gecyp1B85g7wyDaZcTWxtR7Ytr/bMhcyA2TLiac1pPSVLGQJEGLBz5ye8lMSpEB6289ZcWHrMfPgZYORI1K3rdxzK2ENMoslw2ZMXQVh3YxkdZO7MjdCBeIGTAxq4oZAMknmUMBinMZuC+MzqxzJZpLFjZXcPEzbTqNp6zh95zGpqSPGYvF048npKtZxHrqcjrODTqN3Qzfp2LDaeCek43i7Tlra+q2iIfVzNc5UkE9JkfUAcZicS8m86nMobifGc/v8A2ywu9s11Z7NhvI8ZXv285laziV7yOqdm3vz4GWTUsp6zB3sBbHVezrLqMnrJstLTmreBGLqB4mY6tTk1hwBIW4oc+MzG5cdZU2+2TGtdevVl1AZo8agDpOEtxXoZb6U2c5mbwanN6Km3PJ6QsvrzxicA9osqbQZQawkfWmfbXu6d2pUMdp5mdtSfAzGb8nrKd7z1mpxZvJsF8O/HjMJt9sBaZerPZ1AZOYsGTmcsddMzxJBi8ycxhpuRJBig0sGkXTMy2YsNJBhdXzJBlMycyYaYDJlMy27iTF1MJGZMmAhkwhGKsGk7pSEgvuhulIRgtmG6UzIJlwMLSN0XnMBGJpoMnOYsGTmTF0zAIk4EXugHzIpmB4SCZGZHWTBbMspi8wzC6bmTnmLBk5hTQZO6KzJzCGZlwYgGTvIgPzIJit+YboF8w3ReeYZgM3SwMWDJBgOBlwYkGWDSBuZYGKDSQ0B4MuGiQ8tvhDt0sGiA0YGGIDC/EoXMhmEqTAk2YgLuYph4wAxzCtK2gmNDTGvXpiPV5dTDw8sHiA0N8upjSDAtiZhbg9YzfmXWepgYQ3cxeeJBbEadTdwgSCIjfmTvjV6hxxMVy89JsLZme3BEjUc61ccxPM13LM5XE3xrNVEsDIAyZfAA9s0ygGSGlTIzLiaZukbosmQXxLImm7pQ2Yimsi2smpxTTzYPOVNomY2cSveYm5xZ1qNplTbznMyG0yO8MvVns2i/En6VgcnMw7iZKAk8y9U7NwvBHMzs2WJzLpUWGVibKWDcRJC24ggE5zE2A54jQpAlCcHGJuMVKWkDGYPZx1kDBMo/lLhtVL7+CYt0JPEkrLKcDmVGdlMofKaSAfCKZBmVmwnnMjJAMYyyuJWSXYmUyZoZciJKyxmq5lgZUyJdZNFntlhZxMxzmWDcSqf3mJHezOXzK7jmMXWrvJG+Zwx85O44gNZ5QvFlpQtKlNLSsXuhuhlcyJXdI3SqsTDdIzDrIDMqZYD2SdmY0wuQcxxQ+UqU840wqSJbbALGmLIJYj2QUTVXTvEzbjUjIRK4mx9PtiHSJyW8SCJGIwrzKkS6mKZ5lg/EjEMeyNMX3SQYrJllyY1ZDAZO6V2kiQeJlUMZBMqzYlC0uphm4D3yjNkyhaVzAuMEcyCSDiU3SN8K6WgtVCTZgidXTX0WW53dOk80LMRiXtXypnPlx1048ser1uk3171HJ9s81qC9VpVo6rti9AA7lh5GZ9XrK7234APnM8ZZ8tc7L8IF/hLC4zCbPW4lhbOmOWty3Ey3eTELPbLmzjrJi60G0SRbMu+AeMXWvvZYWzIG5lg0zi62C2SbJjFmJPeSY1rWLJU2TN3hkGwxhrQ1vPMjvR5zKXJkB4w1tF3th3sx95LbzIutPeyy2ZmUNmXRsSK74aWDRIMnM4Y6nZk5igZOYwNBkgxIMuGzIaaDLAxQMsDIpgMkGUBlgYVcGSDKSwkFwZOZQGWBg1aEMwjFTIzJ+EjEmLqcwlcYkyLoMgiTmECsIGErIzAGRIhVs5hmVzJBmcVcNL+EoojAuRMtRWTtOM4jFryZtppyBxIOdyOoxAGdLUaYMnA5nLYMrEHwhV8wzKboZhF92JIaLzANzLgbJiw0tukFoCRnMmBIlsysBAvniG4ysmBcMZOZSSDAYHMuGihLCRTQ0kMZQSwEC++TnMqFlgpgTmHEAp8ZO0wJEsGlMYlS2IDt0gtE75RnIgOLgQW7b1mU2eMUb+cZxA3nVe2LbV5OMzEbMmV6zWI3DUnzjBfkTnAy6tiXDW/vpRrM+MyG0yDbxHVO0Ods8RTYMp3mZYOviZuRm8tVxiRmX3KT1kPtxkTeMapjMg8SyuuMEQLpjky4hRMUzkRzFMdRM7kec3IzqjPFl8yHMquCZ0kYtSTK5jNmeJIoJMqEEwj30xAyInZziWWM2UypcnmbF05xnHHgZjVcToae9gNpGRM8q3xh9NIWvmJurwDgR5vUjHSVLbxxOcbc1iQcERbAYmm9CWJ8Igj2TrK52EHIMqTGsIp5qMKyC3hKs0oWmktM3SpaLLSpeXE1cmVMqHHjI7wZxLIxaktFsYxlBGcxZImsZ1QyhMs3EUWjDVsyJUHMsIEYgF5lxzLhZNXFBXkcSGQrNCDmXsp3dBxJrWOeTKHMdbUysRF4M1rOFkyN2JZotpUxO6TmLhAbuk7+YrJk+8QHB4xXAPMzbsSwOZFajaPCVLBuoicyQZGmgVBxkSr0lRmFdm2WZ9xmVyE9I2q0rKPgynSU+G3vweDFOQYgNLq0mKNozKlZY+ySTxBhZSRsOI9ACeZoFakSXkvVztvslwse6KGwJIr8Y06lgYlGXMewA4iyOekmrjI6nkiJIOZvavI6RT0gSys3iy7TIIj2THhKMsumEEQwfGMIkYl1MUC5lgMS2JPEmrijdIl1M0HEqVBjTGbkSN2I5kimT2S6mJWyW7zPjE7cGWxAaHlleI6ScyK1B5O+Z1aMBkaM3Sd0XmTMi+6BaU5k9YXEZhmTtMNsmrgBlwZTGIAwHLLA8xIaWU5kXXoBJkSZwdNWBhmRCFXkyok5gXDS4MUJdZAwGWEWDLAyLq4MsDKAywMYq4lhFgy4kVcSZAkiBIkwAlsSKqRIKmXCy22RScQjCsjbxAXIxL4kYgUMqTzJaVlZTJErnmWBkWU5BNFSgzMhj0fE51tqrrA5mynGJz1u845NUFmVbnr3DEwW6HqR1mtbwVzmMVg/vgcR9JYPCZjlSQZ6VqVYdJg1WgBywE1o5O6RmXvpNR58YrMqLhowGJzJUwrQJcCKU5jkEgkCTtl1WXCSBOJGI81cRe3mBXHEmMA4lGHMCQIwCQi5jCMCQAEYq58JRY6viBZKifCM7qMR8dI4EGajNuM61eyWNPHSaVAkkTXVnu59tRAziYbiV6TuMgYYim0qMuCMzPVqc44QuOZbfkdZftHSmj10HHlMHfEDGOYxrT3bEXuU9RFGwmQDmakZtOGPOSOPGLEtmbxnVsw3ESAZDMAJcTU789TJBGOszu+DmKNpPTianFnWlsLzmKe/grEmwnqYixjmdJxZtP8ApDKc5g2tJHBmQnxiyZ06xzvKt66sY5Mo1+76rGYg0AcS9YnZq75hxkyptJMVvMuhHjLiancTxLop3cSdgIyDL1tt4kqxoUDHTmMRSOfCUr5Gcx4sXxnOtwl7OTxFd2HbI+UZdjJIlKH2Pz0l/AYKePaJZdy9OIxrAec8RQvUnGZPNXwGYk9JZXIlWYHxlSZAxmyIhjJZotmmolUsmWxo6xpmczcc6WzRZeDmIcmdHOrNbFm6UbJizNSMU02kyveY8Yo5lSZplo789MwFnMyliJAsOZUa2syIsmLD5EkHMimKZcGKEsDI0cpjBEKY1Wma1DQeRHrZkYMzZjq/OYrcRZRuO6Isp4zN2MiUZB4iJVxzLKzElPZOo9Yx0mZqgWmpyZ6sYX2Se6M3rph1h3I8o7HVg7owNZxOiKR4CD6bK5A5k7HVymGJasTRZSxPSUrrw2MS9kxAEk8TV9GGMgyvcSdl6s+TLDMb3GOollqjVnFnOZGCfCbGr46RbJJq9SAIE4jdvEqUzGmFhzGbvVle7k7TGmLo2OY9bfnMw4lhxJVi7nnIgHlCcwEimjBEsKgwzFLHpxJa0q1eIo1kzcNrDBjE06tM9lxyDS2cYi2qPlO82kU9BEX6XavCx3To4bV48JQidKzTk9BMtmnIm5yZvFnxIIxxGFcSrLkS6zhZMgtBjiKLShmYYBit0N8C+0HwgUAkB8Sd0ChXEoRGnmRtzLpiiiMENsMSWriQYwRcsJlVwPOOWsdYhTGq8lWLmvBkGvIlg8ndniRWZ1KmU3Rth5iWGZUSGlg/tiTkQzA9SJMrmSDOWNrSZAMkSCRJgJIkVIlhKiSIVcGSDKiWkFgZYSglhIq4MuIuXEKYJcRYl1MimKJcCVXmMElVAWBEvjiTiZUrbDHEaFk7JFZmGJQx9i4ESQfKaiUthmLPEfjjmVNY6yskyQZLKRKdJcQ1WjA/tiAZYNiZsalPDSC/MVv4kbiTM9WtbabH3AAzpUt5zlVHgEHBAm2psgEkzFadQNkSrgMMTMtrDzjUct75DGHXaXvUwOo6TmnSsvBBzPR7Aesz36cD1gJdHn2QqcHiAmvUqN5yJk6TSGqcTRWeJkUx1bcwNqEYlsgRAeWBmVML8SvBMqZAMB6LkS3dZ8JRGxHKcwKFMdJO3IjQAYFcRgWqxqCU4jEPEByKMzQMATMGErZfsHWXWbNaw3kZO/2zANVk9Zfvx5y9k6tm/Bl94InPN/tkjU48YnJLwPvrWxSCOs4mt0aVISoOZ1DqQ0z2lbcgw3I4G6WUzVdoCr5Q+qYg1MjYInSWVzsqymWlACJcHE0ILCLdsRmATzB0DDEsZrG9uOsUbV8I23StnOZiYMjEHwnbjJXO3DzZkRbNzF7jAmbkYtTnIlTCE0gkiAEMQi4SBQwQ4MegBkClDS4JBjQo8pBWTVxet+Osv3meDEAHPEnBzMtaeBuOAYGojocxasRHK+RzI0XuYDBiHbDZmphmKZMyxKV33tjltBGJnerb0i8lTLmprYTFsYoWHEC+Yw1VzEtGsYtpqM1ncRTLNDCKIljDOUlCs0EcyjCblZxnKyCsaRKESys4SyyO7jiIbZdMUVcScS2IQYgyAYdJGZNXFw0YGiRLgyVTlaPR/HMyAxiviYrcbq7JLtmZVfpGCyZaXOcRP50ZuzFOwU5EQpytgYlsAmZO9lxdA2KVXrL5VjxMItz4y6We2SxqU9qlIiG04DZxG95kSN+ZNphWwqOsoQc5HEeWBEoRgymJAyoJlQBmHIHBgDgwYGzFlcxhMjiBTpFsRGsIphKI3SM5lSPGQIRbMmQBJHSRUQlsSp6wYsp5mmvlRMi9ZoqOOJmtRqWvoRNdYImWt8ETamGWcuTcWxKWLkYjlWQyeczrTE1JxwJks05IxjE6uyUeoeXM1OTNjg2aYgxDVETtWUEkzM2m9k3OTN4uNYhPhM7VnyndbRFvCJs0OOqzc5s9XFKkQwZ030m0dJnOnOek12Z6soEkAzWNOT4Q+jnOI0xmxJWaPo7eUkUEDpGrhOMwCRvdkRiVc8yaSEd2fKT3c6FdKnwlbNNjpM9msc/aZIBE09y2ekqamHhGmFBuJO7Egq0NplRBOTIIyIEESMkQKlcmRt5loHPGIHoQZOZUGGZlVwZYGLBlgZFNBlgYoGXXmTBbxlwIACWmaDEkQgDIupEsDKyRCrgywlJYGFXEYsVul1aRWhI0RFZj1masXAzLhZC4zGgCYrSu3A6SMGPUA9YzulYSKx7A/WSdPu6R/cFTHIMLA5r6fEU1eJ07VmZ0ESrjA64iGWa7wBwJnInSOdJzgwzLsuRKYM1iDMsvWUX62I5Bg5kqxopA3DJ4nWqqUkeU49RwwnR01pD48JxrpHSAXpgQAAPAiFfnrHo/GZBb7JV13LxDJJl8A9JUcTtKs1nKqTmctiQxBGDPVXUqwnE19GCWGMxFYRGI0UuT1lhwZpGlGjlYTIrR1Z8ZMVoMrjniSpzLBYAuQY9DxEgY6xqGSq0oMxoTIiq2E0IwxGIQ6YBwIhWIOCOJqsI8JksOBmQhrWADiZL7vDMo9jAGYbbmJ68S5oY+pZTmMXW5ExF8jmV3eU11TXQGqPnLDUe2c4NzGKxjqdm36Rz1k/SJi3Q3y4dm76TkSrMrc+MyB5O8y9U7GsAZRhiRvzAvxzNyMWozzILYlS46xL2zcjNprWg9TM9yhucZibLc9DAWGdJMYtSUUrjAEU1RHSWO4mT6wHSbYpGMQEYw5lZpkSRiHhCBOM9I+sY6xKttjA/tkoeJbAiFsxL98JlrTNiiQVkK+ZJyRIquIwcSBJzCrjGJUyu/EN0ggjMU9eMx2eJDCXRlZZQ8TS6iZ7OBNRmwsmQTIzKkyshotpYniLJlTFWizLsZQmWIqZUyZGZpEYkgCGYAyInZmHdESwMYpEa1jOySndzZtBlNvMmmMxTEBHuoi9olMR4SQZIEnbM1QDLBoBZBEKtui3aSYthmDQHkhpTBEnwgMDS6vjxicyN0hrULDJ7yZg/tk75Ma1o7z2ye8Ez75HeCMXWnfKl/bE94IFx5wabuhviN/tgHHnCa0B5VjmK3iG6F1JlZO4SM4kRYSwi858ZYGFhwXMqa5Ab2y6tMtIWkkx6VECCMOs0qQZm1YoqHM0VEqZZQpEsAJztah6MMjMaQDM64EYH9sy3DAgg1YPSVDy6vzC+CW02fCV+i8/VmzeIbxGmRj+jcdIm7Tg+HM6BYRT4JllZscizSZ5xEHSgHkTsMoHSJavM1rOOZ9GHgJX6N7J0GrxKbJdMZlpXHIlG0wPM2bcQxGmOedMR4Q7naOk6GzMDV7I1MYkBB6RyhW6xvdDylSNpmVR3CHwlG0oPjGhsSS8aOfbpDngRB05U8zqsQTEugJzNaY5xqMq2nY84m8V88xqopHSOyY5BpKypU5nVspBzgTLZVg4xLKmN4lhmLDjpGqczbMqvIkhpfgxZGDIaYDLBokNLBoNaFeX3TOGlw8mKbvgHxKZkZkxTt2YxZlDYj63GOslgdnEgmQDmHHnMrozGoYrMcgBhTqzzNKmZlUjpH1mZrRwjFaKBlh1mK1GhTGq8SnSW6TLTQGBhkRSmSTArYZnsOBHMcxFw4grJaciIMdccCZi06xipkEQlsZmkUxLqOZLIVxBZmiykhpqSzbjEx59aNVueZixuV1KH3Y5muvE5dL4I5m9LPbObTUJOMCKV4zdxKijNOf2hUHTjzm5zgTBq3bGAJFjmHTsDkcxbAgzW5IUzOeTNxKqI1DF4kg4mkalaNVpkVo5GmcVoyCJG7EoGhu5kU9bMRou9syBpbdmQaTbkdYixuJXd7ZUnMBDucTLYMnM02jyiGHM1EpJEjHMZiAUZm2FAJfbxLBfKWAlQsgyI3EgrKFjMmSRKmVE5x1i7GxL5zFuJqRmkNdjrFNeW4lL8n4RAJPjO0kc7yPC5PXEeqqByZjDFYxbTLjOtIwOkCIsWCW3giMFSBFnrHYEoV5lRAjAoMrjEupgQa8yhrI5jwZOMyaRk3EdJO4nrNHdL5SRSsurhCWEYmlLR5xT1YPEoFIkI1lgwyItrNsWCwEW+T4yYumd8My4tEylTLISIsI094PGQ1vlFZzIJjF1LOTEuxIl8QOJUZiYAy7pnpF4IhnA4izG8mUYS6EkyhMawEWRNSoqTKwOcyM4lRMMyuYZhTR0lgYoGXDSKcGh1iwcSd8yJYZlCJO7MgmUVk5kGQTAtmRmVzIJkFsyDKlpG6BJMqWkZkEwJ3SCZWBgSTI3wxkyNsCwslS0grzKkQLb/bLCz2xMjmA4uTKlzKAypYShof2y3ee2Zi2Ib4wau8gbMzPvhvyZF08Wcy6vMoaMV/bJi61K0YpMzI8criZxqNCNiPS2Y9485YWe2ZsXXQW32y4t9s5wtIlxdM2Na6IvlxdOct3EuLfbM4ut4uEsLh5zn977Yd97ZMXXTF3th33tnN7/2ye/8AbGGuj3vtkG32zD3/ALZHfe2MNbjYPOQXHnMPfe2SLYxNayR1lGiRb7ZbfmMFusttEoGEtuhVtuIbZG6SGkEOsz2r5TSTmLaUrLgiBzHlc+Ers8MQEZMkmN7nJlhRAz4MkA5jmrx4SqqcwKO23gzLblvCbjTuMBp1hMYQxJ5jg2BMXe46S4tnpxw1s72WV8zF3vtlhdJhrU2PCRux4zKbjKm8+cYa2hx5y4eYBd7ZcX+2MNb1cectumJb8nrHLbmZxrTiZKOR4xW8eckNJi61LYcSRZmZw0uDJi6eGHnHI8xho1bBjrM2LK6CWe2OV8CYK7I8WcTNjcrWrZjl5mNHmhLJitStSdY0czOrgxqvMWNmYkHOZIeBYEcyChme9wFj2OJlu9YGWJWOxi6TMDziOsbGYgkZzOsYtPRcx9aDwmat8R4fiKLiov8AWMZXQuTnmLWyNV5m6ql9CqNy8ERAJ8ZrZ8xLrmSKmtjxNKXY8ZiJKwFueJm8WpXWruBHWPFntnJruCnrxNdd4desxYrRZbMljgmQ9nOIkk5lVLAETO6jMcScRbTUZKIkSTIm2dSIxTFgy4MmGm5hu5lMwkxdMDS26JHvk5jDTd0gt7YstI3yYauTmJYcy+7MgzUhaVjEJciL8ZphcCTiQpl8nylFZEZtzKMuISqGRiBMozYE1EWKiRgSm+RvmogelG6gTM+kAOVM0GyUNvtm5rFwjuDjB5lH0xAzmaRaIFwZrazZGJQQZbkGPKqZUqJrWcQjZECZGMSIE5lgZQSwgXBlwYsSwkqxfMnMrCRUk5kZEiRAniVIhIJhEESCAIEypMCcypMgmVMKktI3SsIRbMggGVBlhIqColHUxkg8iNXGY9ZQiOYcyhGZqVnCGEqQMRu05ga8y6YzHiAMu64bErt4l1nBukq0WTiAz1gaA0mJV40GRRmGZBlc4gWJkGQTDMA5kEScwJEChlTmNABgUjTCZBMaUxKEZgVhmWCmGyACEApkwKkShlzFsYFTKmSTKkygJlGzLEypMoiQeJMMQIBhmG2BWRUhpYNF4kwQ5bIwWTLmSGksabBZmWFntmQPLh5nDWsPLq0yLZGrZJjTUGk8nxiFsl1eZxTMkQ3ypaVJjAw2e2V7yKLSpaMD+9PnDvvbMpc+crvOesYmtvfe2SLj5zELD5y62Ri63Lb7Y1XzMKWe2OV/bM2DWGlt/tmdXlw0zWjw8kPEhpOZBo3SCRiKD8SGeFNDCTkRKtzGAyBgl8cZlFPEnd5w0giU24OZfMg8wDMkYMW3qy1ZyYHlRd7ZcXe2c1bfbLi3wzPdjwa6Hfe2T3/tmDvZHe+2MXXQN3tle+9swd8QYd6YxNb++9skX+ZmAWywsjF10Uu56zQL+Os5S2RqW+2TDs6i3+2PS4NOUrk+MfU5ziZsa10hZ7YwWDHWYVs9sk2GZxrW8OJIfEyI8vvkxezWt2PGPS/2znB8S/e4mbxa7OmNSB4xtepyes4/fZ8YxLyvjMXi1OTvV6gHxj1uz4zz66sjnM11awHHMxeLc5OyLZbvPbOcmo9sYL/bM9W+zYXzFOwxFd97ZUvxEiazXVszcdIl62QZzma2PHWU3AzbFZgxXrGiz2ytiKQTEA44lxNaxZ7ZdbfbMYcyytJi63d5LB8zIrxqvJjWnMAREMpUxgaBIjAreYym0q2cypUSoXBks1dxrFm7xkOW3AxStiW388zHVrscGDCUdOJRbMGOVg0ZhrMwIi88zawGOZksUBuJqM0Ay4MWssx2rk8ATWM6ZmKs1CoM5BnH9Ie36+xtB3zhzvO0FBnE4Wg9I6NXondC5ZMHaeCQT1GevM3PTtmsX1JHr/pnrg7wB5TQt28Zni+0fSCjRVU22hkFnTM7HYfa1PaOmNlL7tv1vZLfTs8k9SV1vpg7/umXGeh84/OZ5/VdpIWDnChejToaftOlqFZ3AJO3nzmbwanKOjmBaZ21VasFY4J85VNSlhIU9JnqutBaULcyheVLxhpyNiNBzMi2cxyPCNAMCARFhpYNAXYuJld8GbyAwlRUij6ompRze9A8Yd5kS2vpCL3icY6ic4agjxnaTXO3G7Mo3nM41Ax1lheDNYxqzGULEeMC4MMgzTNqdx85IYyssIotmEAJIWQAEsBJCywWFQBJlgsttmWpFJJltsNshinMMRmJGIXCyJUiOxI2xphO32SNhjiJIEmmMxQyuyaiBKkARq4zbIbI/ENojTGfZDBmgbYbVmdXGaVM0msecWUxLpjOwi5oZYspNamKYzDbLbTJxiNCTVlsyRpsiNziWDxtMjBbRt8IorjwnScBhM71+UsrNjIBLqcS+yG2aZxBMqZbECIC+ZOeJbEMQIzxKnrLYgEzIYFaM3ZEqKvKMWoiRqRUrmR3c0KvmIBQDzJq4R3fsk91NAUZ4jVryI1cYCkoVm5qT5RL1EeESpjGwxFGaXQxDKZqVmwlpUxrKYtlMqYoZEuVkbTLorDMtthtkVGZI6yQssKzGqjYMSpQiaBWZYVeyTVxj2HyhtM3dxmVanEdjGQAiWEsVIPSXWokdItMLzJ3ERvcMfCR3J8pNVCvGB/bK93AIZFM7yG4mQEJlxWRIKyDGbZBUxoUQZTBzNG2V2yoUBJGY0JJ2SKopIjkaVCSQuJKp6tGK0QsuJlTw0nfiKBls5EzYGBoExecQ3SKvuxLq8RugLMGBrV5bfMy2Sws9si60bpIYRAeWBkqruCYIMQBkiTW5HgsHMnBj+65kGqfTx8srJk9YwVye7xGGlEQlmUiUPEGpkgmUzDMYacGxLrZM+4yweRdbEsj0t9swK0armTF10Vt9scrZ8ZzksxGpb7ZMa10VfEt3gmEXe2XFvtkxday/lIFh85mFntlhYMSYutO/wCcsHzxMwf2ywb2x1NPDRiWHOMzNuJEkNjxmbxXXTq1BHjmPGqwOZyq7DkYMd3hMxeLc5Oj9L46yw1WfGc0PmWDcTPVezoG8Y+tIF2fGYt8BZiOq9m7vBFnGeJnFh84xXBjDVhLiLLcyytJhpoOJZWit3tkgxi6eG9ssHPjEhpYGZxdN3Q3ReZOZFX3SN8qTIzC6uHIllsPhFSynBjDWg3ccxbNulDkyMxIWr5CKWbOFGZyru16dRYdNXqK0uDbe6bls+WPdJ7f1x0PZFtofu3x6jk4UN4Z9k8V2P6WaTT+kI1+t066i7UVmp7q08um0H5Tvw9PZrjy55cev7Q9HtB2qV1Hamp3UVrymSirg8+tkD5icrtfsTSDsy3XaAX6i2vbtpS9SqVKclfcRz8ROo/pB2XqtNXpk0+tD2uM7ahkqDkj1uCPd7pzu1e2U0vo9+Votu0WuL/l7FKbR0AyOSxAx+j7JvjOTFsrzvpR2bQvYA12k1V2tpfUd4FKjNG5c7WI6zH6F9p3dm23hqLmS9Sa9h8V9niPZPQ/g21VmofVaNgbdKalIrcZHXHSe17Y/F3ZPZN+v1OnrCUKCqqoGSDwo954nTlyz+NZk2bHx7Udp3ajtWy+vu6bXcN3L3naM9eT4ezwnsO3NZq7vR/s50VKdRZctZFXrgkDnBA9k6mk7Op9KdN+NNBodAuUGdLdQMocdDZ1PHIyOmJ3Qml9HuxtLXr7KqUpCqGI4DeQ+2Y5cpfwsjn9o9m6hdINR3iAmsC4kHI/4ceJPnPOaT0k7ztijS7O5pForU79wOfaJze3/SW/trt3Xabs9UNT0HT7t3DqDndgnAPXBnlOztV9H7T0TbcV06hX9f8AO9bqTNcfS8eS8/Ph9qLFdSaW64yPbHBcifMNZ6R9oav0lo+i6p9TWLx3SjhiM/VJAGZ9J0Oup7R030nT7tm4rhxhhg45E4c/TvF14c5yM7sgy6giBMkGcnRcGWBiwZbMBgPtklovMMwKXILFKtyD1nGv0TpY2wer4TtMYiwZM68bjHKa4wqbPQ5k7SDidFqgTnEr3K+U6dnG8WMI0uqkTT3I85IoEadSAJIBmpaExIanHQxq4SBLiGw5k4gEuJAwIbgJFWEtmLLyN/tkXTcyQcxG/wBsg2e2MNPkyiMWHWWka1MggyRJzMqWQZHMbxIxAVzIIMcFBkmrIgxlyRKljNJolW05xwMxsTKyk+2VLHwmj6Mx8JRtM46rGw8k94wkG0xv0Zj4Sv0ds9JfB5K3yu4xpoYQ7ky+E8k7jDdGGkiV2HMHlSAlthhsOYPIAkFMxgUgScEyarMUldh9k0GomT3RHhLqYyFDICGajX7JHd+yNMZSpz0kbfZNfd+yQax5RpjLtMkIZo7v2Q2YjVxWsYj0QGLCmNRTM2rIGTyle4LdJpRfOOCDIK4mezWMa1EDGOfOOrqbGMTSE5zGqufCZvJcYmpPlEtpiwyROoayZTujJq45J0efDEW+ixOyaziJeoma7Vnq4j6bHhEnTGd8aTdLfi9cdJe6dXnPopxI+jNPRjRL4iW+gIw4AEvuHR5o6c46SooOek79mhI9UL1jKOzAQcrHc6OB9HMstPPSd63s7b4TP9AOekndernCk+UuKT5TorpG8QJJ0p8BJ2OrnCrEq9JJnQGlbMcujYjpHZccRdKS3Ij69L7J1DpCvUSvdkcYjvp1YvoxAi2onRxjiHcgmTsY5Zp9kjuPZOo2l4yJRacnGMS9jGAU+yW7ub/ouZT6O2cYk7GMfdHykdyfKbxQ2ekuNPmOxjlmo+UqaT5Tr/Rdw8BKnSnMvYxyu6PlDYfKdf6IpXniLfSADOY7GObt9kjbNxo9ko1HsjTGPMuG4k2UnwEXsbMuoYWxKizBkbTDYfCQXL5kBpTGJZFMC5OZQZjhS3WAoJPSZ1rC8kS3OMiN+jnylhp28o2GUtHOOY1Wh3B8oxKCZm1qSo3cS6nMaukc9BGJpHz0mLW5HjtkoU56TSoltg8p9Z8ljIwekMbiBNbUgyvcwM7aY7cxDUHynTRSFxKtV5QOWacSpTE6L0+yIeg+UDGRIAM0Gv2ShSEVWMBlNuJOYU4MZYP7YgN7ZO72yYutHeSwtmXdgSO8IjDW0Wy4tMxJZLd5GGtou9sYtw6TniyWFvMmLroi0S62TAtvtjVtx4yYut6vGiyc8WxqWzNjUrcH5l90zVvuOByZ1tL2B2pqqw9emKqehc7czNjcYtwlhOmPRTtj9XV/EEuPRbtbH+zq/iTPhcrlAy6tOmPRbtb9XX/Ek/4X7W/V1fxJPC+XOL5lladD/C/av6uv+JJHox2qP8uv+JIvlz93MsGnQHo12p+rr/fEkejfan6uv9+RWJWzGAzYvo72kP8ALT9+XHo/2l+rT98SYrBuhum//D/aX6tP3xD/AA/2l+rT98SYrBukgzd/h/tL9Wn74kjsDtH9Wn74jBhzLAzaOwe0B/lp+/LDsPXj/LX94SYusa8zi+kWq/1YaDT6+rR6nUnaLHuCbB58/KdS7sj0pvt7unS6fS1HINhvDn2cY/lPLekv4NPSntrtT6Uj6d1AVB3loBwByenn4Trw4zfNc+XK54jkdo0anR9iV6ftTudVXQrIuoru3ouCSOh+sQcYM8Q2+kKyMcA7lI8DPs2n/Bve/on+JbqqtLaLO8OorYWGw+3IyB4Y9k8rd+CD0prfu6W0ltXXJu28+7E9PDnxcbx5ORo9Z2V2xpy/bS6h9QSFr+ivtFKD/dPUHkw9JKNUnaNei13apPZqqO49Yse6H1SF+wfGdIfgg9LEfKJpOOmNR/yl7PwU+mttotc6d3VdoZtVkgeXIl3jvynXl9OX2NqL6vR7V6fsqtfXJGpudtrd3jOM54HEfb6U9r+k3Z9HYosrY2lEIZeePzsjwm9PwVel6dn2aT6Povylgct9I9mPKdz0N/Bn2v2NqXv7Rp04f8yyu3cye6S8uHys48nW1Wo7R0nZ9ej0+kLaJKFrLq3dW3WcD1c8jPznzz0ov1X401DX6vUU06o5Sq5WJQAY2EHy/rme17d9F/Tbtjtau1adLRo9Pb3lddeqw1hH1S3tm70t9Ce2O39JUKbKls4a5WbkttxhT4DM58bJfLXLjbHyzQ6TsjVtVQ2pGks7sk6jczIzjoD+iOvMx6nszXvrrlOlLNQoZ/o4LqFx9bI8Mc5nvNB+BztPu92q1FdBy35FX3j2cjHtnrtB6L9o+jfZtml7H0i6l7GyX1N4weMAH2Y8J0vqSfDHt18t7J9DO19bo/p4rKeqTpl7wK7v4cHwnrPQbT9r6Y3jtbahtyuy9tlzWA54B+tkE8iT256Cel/aPbi9o6bT6OoqFyF1TBWx4bT0HsiNb+D30y11lOoNelov0/q0tXqeVXJI5PORnHumeVnKZa1JeN8R1dX6T6LQamjT64bLLlZiajvWsBsesR9vlOrXdXbWtlVi2VsMq6nII988F/ok9L2LWu2mNhYk/wCsZznqc4nrPRj0W9Lezal0XaFGlfTDe3eLdlgx5HGOk5cuHGTxXTjy5b5jqBpIaax2D2iP8tP35Ydhdofq0/fnHHXWPdDdNv4j7Q/Vp+/J/Eev/Vp+9GDATKGdH8R9ofq0/fEqewu0fCtP3xLEc44MoZ0vxB2j+rT9+QfR/tL9Wn74mmcc6Tmb/wDD3aX6tP34f4e7T/Vp++JUxg3SC86H+Hu0/wBWn74kH0d7T/Vp++IHOLyhedI+jnan6tP3xKN6M9qnpXX++JdZyucbBKm2dA+i/ax/y6/4glT6K9r/AKuv+IJdhlc43e2QbvbOgfRTtg/5dX8QSp9E+2f1dX8QRsMrn997Yd97Zu/wl21+rq/iCH+Ee2v1dX8QRsTKy16gAg54mlbkbGDJ/wAJdtfqqv4oll9Fe21P+zq/iiS4vlO4DqZOeIxfRvtvjNdf8QTRT6P9qKuHrT98TLUZAJZV5m78Q9o/q0/fEsOwu0B/lr++JGmRUEZsE0r2Lrwcmtf3xGjsjXD/AC1/eEzdajGKhGrWuMETUOytb+rH7wkjsvWfqx+8JnKvhk7pfKS1anwE2DszWfqx+8IfizV/qx+8JMq+GHul/REq1C+QnQ/Fmr/Vj94SD2XrD/lj94RlPDjW0jJImY8HGJ27Oxdc3Stcf8Qiv8P60/5a/vCams5HKdVK5iTTnnE7n4g1mP8AZr+8JB7A1/hWuP8AiEvkxwjR5CSKPMTtn0f7Q/QX96SvYGuB5rX94RtMjhmgyRSQek734i1n6tf3hJ/EWs/Vr+8JNpkcZKOeRLtQD0E6/wCJNaP8tf3hD8S679Wv7wk8r4cQ6cfoyDpR5Tt/iTXZ/wBmv7wkjsTW4x3a/vCPJ4efOn9kj6OJ6A9haw/5a/vCVPYOt/Vr+8I8mR5/uBDuJ3T6P679Wv7wh/h/X/q0/eEeTw4goEulIHOJ2PxBr/1a/vCW/EOu/Vr+8I8nhye7EsEnU/EOu/Vr+8JH4i1/6tf3xJlXwwKsaoAE1/iPtD9Wv74kjsTtD9Wv74jKuxkx5SNs3DsbX4/2a/vCWHY+u/Vr+8JMpsYNnHSU7rJ5nUHZOt/Vr+8IfifWZ/2Y/eEZV2OdsCwxOgex9b+rX94Sp7G136sfvCMpsYtuYLWAek3DsfXD/LH7wlh2Rrf1Y/eEzlXYyKo8RGJWobgTSOytZ41j94S/4s1n6A/eEnXkvaEd0pHIi30qZ4E2js/Wfqx+8JP4v1XjWP3hJ15HaOVbo89JFWjI6idf8X6n9WPmIfQNV+rHzEucjeLCugRuZddEBwJtXQ6kf5f2y30PVg8Vj5x15Gxks0NbIM8GZz2bWDjGZ0/omqPVPtEn6JqPGvPxEmcvo2OLf2UoXcsxtpHTpPRNodY3GwY/4pX8W6naQahn3iXOX0n8XASlz9YcRy9n7uZ2F0b1nFleAfExjaZSvq9RJbYuRxjoAB1kroTidKyhl5HMooIA5mey5GT6DuXG0ZHjEvoyo3bZ2sZ5Xx8oNpRzxmOy5HAOmYnIEDpnTnGZ3W0hCZC9Ilq8j1hL2Tq4VgIPSJsDY4E7dulUzI1KqcECa1nHKCnygUz4Tp/R0Y5wBIbTA8BZdOrlGgnwlTpsnGJ2F0fnJOk2t0jsdXH+gEjgZlToG64xPRU6ZWPMudAA2fCTsvWPJtpGBl0p2T1B7MrsHTmZ7OyQI7p1cdVyOkdVp9xHE6H4u29JZKCpxiZvJuRnXRrxxHfQ8DpNQSOUZGCJnVcxtED0ElNHjw4nT2ADpJFYKybRmqqXHTpHJp1z0jFr2+EuMTKvmIWXAmptIy+EoaWAzjifb18YoCWCZjFWOSv2RoSKD1xJ7k+U1rWR4RopJxxJq45x0+fCLbT54InXOmPlFNpz5Rpji2aXEQ9GJ23p8xEPpifCXUxxjSfASppInX+i/wC7KNpseEqY47VESNhnUbTc9JU6TPhBjmbT5SCh8p0zpD4CLbTeYl1MYOkmbPokqdNiBmwYZImjusHGJVkGZFLFkYtuB1le7gUMGmraDGrdjxmMqRDJEmNSvonoP2MmorPampTcA22pT046me3nG9EQB6K9n4HWrJ+ZnZnm5Xy9XGZBCEJGhCEJFEIQhBCEIUSZEIE5hIhAIQhAJEmRAJEIQghCEoJMiTAIQhIohCRKiYSJMAhCECJMIQCTIkyAhCEKIQhAIQhAJOZEIEwkQgTCRJhBIkyIUQhCAQhCAQhCEEIQhUwkSYBCEIBJkQgTCEJAQhCUEIQgEIQgEIQgEIQgEIQgEIQkBCEIBCEIBCEIBCEIBCEIBCEIBCRCUTCRJgEIQkBCEIBCEIBCEIBCEIUQhCVBCEIAQGGCMgzn6j/VrNp+qek6E53bGe6rI67pz5zY1xvlU21sOYtlrPIImJSw6ySWInnx2bq1GMDrHrxOZU9g6zULwq5MmK2Ag8RdlSkZAESmoHjHC5TxKjHdQ3UTBbUSemDOyxUyj6VLAT0OIVxACpwZoq259scdHhjmA0m05zAHUYGBKgZPM1rUCoGJV6OeCJUZyo6ARyozLgGR3eOssvBzmSgG5Gl3cEYIEGs8T84g2gwq20HwiHUKekubB5wKixIRCAYjNq7c5xMzZQ8mVewkYEYa0d4ueY4GthxxOV3jd5tPEabmqXkgg+Rl6p2bWdQevEW9qLzuEwPqt3tES16kciOh2YBWG6yG0yt0EshjRPpvmue2iwciMo0xz6wm7bmWVRBjONMBjiaa6k24xCu2p32JajNnG0MCcx4RsjKn4CRSTVK9wGPIm4VZHQSDpyTkNiTVxzrNID0Ep9BBE6TVFeq8ecp4zWs2OeNEM8rKt2ep5nRODIIl1HKbQDHTMX9B/wB2dcpmUKHoBCOSdGPERT6LxxOu9WBElOcR5VyW0mPCZLNOUbOJ32rHjMt2nDAjEsqY4NtZJiMHdgzsNo85BiDoDknymkZEq3eEt3IzibUoKcEfGQKzk5HSBjNAPQRL04M32o+3KzHcrA5MD6v6JjHot2ePKr+pnXnI9FDn0X7PP/hf1nXnkvy9k+ImEiEiphIhAmEIQohCEIIQhAIQhCiEjMIBCEIREIQxCiEmEqCEIQCEJEAhCRAmEiEC0JEIEwkSYBDMISKITk+k3pDpfRbsS3tbWV22U1MqlagC3JwOsp6Lek+g9Lexx2n2eHWvvGrZLMblYeePYQYHZkzk+kvpFovRbsW3tXX7zVWyqErGWYk4AEp6Lek2j9LOxx2poqraqTY1e20ANke6B2YQhCCE8R6S/hS7K9GfSBuxtRoNZqLkVWZqQpHK5GBnJidB+GL0Z1etr0mpr1vZ7WthX1NQCfEg8Qr3sMyAQwBBBB5BHjDMImEiTAITz/YfpfR256Q9q9j16DU0P2Y+1rbVwtnOOPLpx5iegzCiEIQghCEKIQhAIQPAzPLein4QuxvS7W6nRaIXU6jTjd3d4ALrnBK4POP6wPUwnG9KvSjR+iPZH4z11VttXeCvbUATk58/dOj2dra+0uzdNr6VZa9TUtqhuoBGRmBphIhAmEIQCTIhAmEiECYQzCAQhCAQhCAQhCAQhCAQhCQEIQgEIQgEIQgEJEJRMMyIQCEIQCEIQCEIQCTIhAmEiTICEIQCEIQCEIQCEISghCEAnP7XOKq/+KdCcrt59mnqP+//AEmeXws+WAcniMVA3jMSXRq34nDHXW0IAOZYBR1EyjUkiAvyJMNbgKyOkrx4GZF1GJY3DMYunbsHkyxtImU2ZMjfmMNPa3nmV7wxXWA48Iw09bcS2/xmYmT3nnJitSnd1ElkVYhXl2ckSKo7bQfGI2M/QGalcDGQPbHB6j0UCEc41MDggyULLnribHZM9JR1XwjRhvJIxgiLDhVx0M3FFPUCLeituQMESyjKw3IdwyfOZba3684nRKKOMSpROhHEus45oz0xLd2GHSdhdFW9YIA6cGZm0uHwciO51eH9Eu237X7OI1DqdVSdr4Iyw8GxO2mu0zWOnegd2MsTwMe/xnyo6HWUXJdSWqbHFlTePtnd9DvoKjU0WVizWhTsFjeqw64+c93D1ePLw8fqejy4+XuTq99atQhZWOA5BA9/tnmtd2t2lZvoo1VW/v8AaGbKYC8kD38CN7D9JLe1dZbptT3QavhRUGz1x7pK9l6PUnWUaa61brW7wrcOnB6EeGZ2nj5ca8J2h24mp1V2opa/Rgg7Eqbjd458sz6d6KekL9rdl0tqUFTMoVHzxaQOQPbPKanRpoOwtHp+0OxadTq+9cIinw6knbJ9Hu/7K7T7OGqB02g1frVBGJTvOcA7uVPhLyksWeH0nSa2rUUsyOzCtijbxggjzlm1iLjCWOGXcCi5/wCjM2gTS1V2JplIU2EspyfWPv8ACX1SCyvYrd0SeLAAcfdODocdbSiBrH7vcQMOCDk9BB7KDYa2dBZjO3cM/Kedqo0v43rVO2dTaxBZ6CysuVPU/o8+U8Z6Va7VU+keo1XYuuufulzeu7Pd/eP5Zm5x2pr6Rq+0NFor0p1GsoqdxlVewAmNFgIBBBB6ET5mvb/Z/bGm0qdrUmoYdRYwHJAGOeuOonqPQvtB+0OxqtoCVabdUwK9SMEEH3ZzN5k8ud+Xpd0MzBR2rotS9aVahS1oLVg8bwDgkfHw68TYDGIscEShQeUkmGYTSymYt6Y8mRuEYayGn2ShomwkGVbEoydwCOYp9OJsPPTxnLbt7sg6saX6fULecrzwR1HSBZqwOJl1HcojvYeK0LsAMnaPHHUy/anbPZnZ3Zrai3UbbbKS9CnBLHoOBmeO7N7au1fY3aVp1LLr1ChbXP8AtEJ5QeR8sTO78Nzh9vu/owQfRvQlehqGJ1Z530AYN6B9jsM4OnHX3mehnnvy9U+EwkQkEwkQgTJlZMKmEIZgEIQgRCEIBCRCBMIQhBCEmFRCTCBEIQgEiEJURCEiFTCRCBMJEmBMJEIRMJEIHiPwxf8A7c6z/wCLV/8AkJ5P8FV9vox6TjsLUuTpu2dFVq9MT+ntz/cP/KJ6z8MP/wC3Os/+LV/+QnmvSrs++j8Hvor6VaBcazsaqliR41kDr7MgfMyKt+Fa+30k9JNL6LaVyKtDprNbq2HgQhIHyH/3Tj9idtdu+jv4HtP2r2JetfddoWLqFaoPlTjB56c/zna9CdJf2p6P+lfpnrkxqO1ar0pB/NrCnOPjgf8Almr8GfZNXbv4IdX2Xb9XVWXVg+R4wfgcGB6D0k9Mj2f+DX/EmjdVv1FFZoyMgWPjw9nPynT9C9T2rrvRPQ63tm0WazUp3rEIEAUnKjA9mJ8S0Or1fpFoOwPQCxXW7TdpWLqPYgP9AX+Qn6HrrSqtKq1CoihVUdABwBA+L+k3bOj9H/w8p2nr9/0emld3dpubmnA495lfTv0s7G/CEdB2H2PUtV/fh21eu20Ki4xgEnJznp7I7t/tHQdlfh9r1vadqVaSuld7uuQM0kDj3kRn4T/S30N7b9GjoezGp1naL2oaWpoINfPJ3YHUcY9sDu+knpF2v6M+lfop6P6HVL9E1C1VX7qwxcbgpOTyOJ0/wo+kfafov6LV6/sq5ar21SVlmQMNpVieD7hPnfpMuv7CX0C7W7YrtI0lSd8SCWXa4YA+3b/KdH8Lfpr2J6QejWn0PY+q+mH6Qt1jojBaxtYAEkdTk8eyB3PSv087Z0C+j/ZPZf0erX9r0Vu+r1A9RC2B06dflNXZ/aH4Qew/SPSaLtqhO3OzdXgNq9JRjuMnqcADA9vh4zl+ler9F27L9HOzPSnszU91fpKzT2jU20UZUAjPyJGDPPVao+jHpn2To/Qz0m1HbOm1dii7S7+8RQSBg446ZOeoxA9X2D6Zdta30j9MdHffUauy67m0wFSgqVZguTjngDrOV6M+k34SPTTsOw9k3aKh6LSLNZcijfwMIq7SOPEkeImf0X/98Pwh4/Van/8ANp6D8B3/ALjW/wDzr/8A4rAt6A/hA1+v03bWl9JlRNX2Kpe6xFC7lBIYEDjII8POc3svt78I3pxVqO1+wdToey+z0sKUU2qrNaR4ElT8+JyewOzre1vSv8IvZ+n/ANtqE1CIPNu9OBOX6FaH0Ht7Ito9Je09b2b2lprWFlRvatSPYAOvgR1ge77D/CfqL/RHtrWdp6FR2t2J6t9KcK5J2g+zkEH3Tm9n9s/hN7W9Hl9J+z9d2dqamyw7NqoDNgHGOmc+zPSU9E29FtH2D6Q9sdk9hdqazQBBTeNTYGGqTJyVGPAcn3zz2r0/oXV6PW9vejHpLrOx9eql07PN5L78/V45+OTA956W/hC7T7B9B9B2p+KW0naeufujTqVOKGAOSR49OPfMb9ofhO7DOj7RuOl9I9Hew73T6KkFkBGeCoHHt5mTU+kdWp/BX2XqfTfsbU9o1aq0o1qAKyYPqWHpgkZ58fjPL9uHsr0Ur0ev9BPTDVX322hRoVs3nb15AHngYI5zA+/Bt9QfaV3LnDDBHHjPzP6NdndrUU9oelnYth+k9ialGeoDO6tt24+0ccjyJ8p+ktFZfd2bp7dVX3d70q1qfosVGR8DmfLPwFKr1ekSsoZWvrBBGQR68C/4SPSHR+lH4JNN2rozhbdVWHrzzW4Byp907Os7a9IuzPQf0e03oz2RZrdZq9LWpu7stXQNq8t4c58eODPm/wCEr0c1voZqdRotET+Iu1LRfWnUV2Ln1fYRn4j3TvelvbfaOk7N9D+ym7Rv7L7G1eiqOp1OnyGzwCMjngYOPbA6PanpR6fegWq0Op9JdRoe09Bq7NjrSgVkPiAQB4cjr0mz0u9N/SHsz8IvZ/Y3Yy16mjV6dGTTsoG923AEt1A4BPsBnz7090norpKdEno72nre07e9zffbcbK144GcAbjyfhPX9sf/AL6+jP8A8nV/+NkA1vpp6e+hXpFp9L6Rrpe06tejdxXplVRu6AKcA8MRnOeDJ7a9LPwh+hXaWi1vpA+g1HZ+ss2tRQoxX5rnAIOD1yRxH/hb/wDfT0O/+YP/AP0rjPw8/wD6B2V/86f/AMTA6Xpl6b9rJ6QaH0V9FK6W7S1iCxr7hlalIJHB46DJznjwM53+K/TH0J7f0Gk9L79J2j2f2g+xdTQgU1ngeAHTI4I6eM836a9laLR/hI7P7Q9IDqaux+0NLUDqKGKlGFYTqPIgE+wx+s7N/By3bHZ/Z/Zlvavbmq1Fg2rp9VuWvkckkfy8oH2+VawKcck+QGTJUbVCjoBiUp5Teer8mBPeN+qf7Pvh3jfqn+z74lbLBawdyoYsFOQQMS1Vjhbd5JKcgNjPT2QGd436p/s++T3jfqn+z75n+lWblU1ZJAJ2gnGZb6Q+zftXDHCc+3HMB3eN+pf7Pvh3jfqX+z74j6U43eovqAlufI44kHUXIbNyqSGA4yQoxn3wNAtGQGDKT03CXlcCxOcEMJFRJrBJyemZBeEIQCEIQCEIQCEIQCRCEoIQhAIQhAISYQIhJhAiEmGIEQhCAQhJgRJhCQEIQgEIQgEIQgEIQgE4vpO23R0n/wAT+k7U4Ppb/wCwUY/W/wBDFHBW6OW7M567pprQlfIzGNa2LaPONS5R4TAN2Y1Q2MyYa1mxfCSr5mUboyt/OTFaM5k5iw0sDMquGlg0UDLHpCmZGIs9ZGcSMiDVtxHjAWnMr1kbcmTFMNpkrfKivPBMYumHnM3GkraCeesaDvIEQdMQeDL1hkfJPSZqr2Bq+vjM5t8Ok3WtvrBxnMwvRuJiUU73Bhu3HPhKGgK2C0eiJtBB6dZajRXbsrAEXe4dMjqIt7No48ZmLtuIHOZnFfJadU9CHBR6/wBAcnE3aS3Q6lq9RWih87kuXgZHgSORPMV6rT36rvVsNaohVH8ck9SPOdPTXaEXXjTMc2ACsD6p9/HUxy4Z5/LrOe+Hd9JO0nq7PSzS00qzMrv+UAJ56cdfeZxexr79dqUHZtqaR9PebTQX3NaMdB5+XxjatG/aL/R7O4etzgLacFT7CJzPSah+ze06tVpaRS9eFs7skcjofZkT6Ho/+ROX8b8vD6v/AI94/wAp8Pf19ndx2m/aC2W3l09SllBWo+JB8/Z7508nVVB0Sthjjd4MDPAaP0j0/Y91euGpuupuqCNQDuZWzyTk+fzE7C9uaip1p03age/UsLMaqobalP5uM5H2zvZXl+HqNNVfWLUtcEP0sThh8Ok2u1fdnvD6oHrZGQZgFqaju/yxD1EM6Vn2eI8vGXTtGpjjBA4AyMEk+yc7GpWTtLs7UU12avsDTaUa691NltnGRPHajRduaY1vqewldbWZNQmnqHPP1sjzB+ye8vtpoIt3IjZ5LHz4nkO2+0vpnpJRoLO1jp9IyN3jK20g/o5HunTjazccOz0O7VHa6aL6KzaR2BTUHpUvU58jPensrSNptLTpdYmloofLd0dpY9P59Zyu3F7R0Ho3p6uzdSdT3J3NqLcliB04HXr4zidt1ajW0UHU6zT0Wt+WtIJINgABGAOAOPmZrzUI7aXU6D0j0adm3E00v6qJlwr59YnzzPfjX0aSoNq9UFDsQpcYwf0fhPL9gaenU6HVLaultqqsWyuyvIC2Y5JHX2+U5Nmt7Moobs1vpXaj6osLL3yAG5K7fLnyhM19H02qo1lC36a5bam6MpyDHCfJOxPSK3sHtMIodNKXzfSxJPkQM9SJ9aqdLaltrOVdQynzBGRHLwnVJEggRNOto1GnS5LAFY7QTxk9McxxBkMVIHnEXWpTW1lhCogJJMZqLa9Lp7L7W211qWY+6eB7Y1faHpPpaHIr7O7PstYVd7Ztsv46Y/r0jScdY+2/THVdq2pR2ebdNp9/1q895YPIThaQO3bKYe06nvcM7esCfI+/pPU670a01+m0en7O7S09VFFTd9bZYSyt1IAX63lkTz/aXZNegrVOztQuvtOXtao5FWDwcDp49T8pqWV0kyNj9m6xuzB2fqqKl1mptA0ge5RsUE5UZPAz084qv0R7Upq72zU6LT1Vgu2/UgkgcE4XM8+h1WruqrDgsrBU3NjGTnP/ADnt79PSdFd2vpHTV/SNN3DIBhxZ9Uqg8urE/KZuxrH2X0Qpo0/ol2ZVpjmlKAEOSePjzOxOB6B1W0+g3Y9dylbF0wDA+ByZ355r8u0EIQkEwzIhKJhIhIq0MyIQJzCRJgEIQgEIQgEIQzAmEiEAhIzCBMiEiBMiEiUEIQhBCEIBCEMwCEMwhRCEICNdoNH2npW0uv0tOqoYgmq5AykjpwYNoNE3Z/4vbSUnR7O7+jlB3e39Hb0x7I+EIRToNFp9ANBTpKa9IEKdwqAJtPUY6Y5nJ7Vo1no/6Psnoh2LpHvFoK6VQtSYP1m6gZ6TuwgfOvwf+gva3Z/pDrfSj0k7le0NSW2UVEEIWOWJI49gAn0aRCBzdd6M9g9p6ptVr+xtDqr2ABtu06sxA4HJEjR+i/o/2feL9H2J2fp7V6PXpkUj44nThAz6/s/Rdq6VtL2hpKtVQxya7kDLnz5mFPRP0cr0J0K9h6D6MXDmo0KVLAYBPHJ5M60IGXU9l9na3RLodVodPfpVAC02VhkAHTAMR2Z6O9idjO1nZnZWk0jsMF6qgrEeWes6MIVip7D7I09+pvp7M0tdusBGodaVBuB67j459sb2f2ZoOydOdP2doqNHSW3GuisIufPAmiTAx6XsjszQ6y/WaTs/TUanUEm66uoK9hJydxHXnmZu0PRX0e7V1X0rX9i6LU3+NllILH3nx+M6sIFNPp6NJp00+morppQYWutQqgeWBOUfQ70YbVfSj2B2cbs53/R16+fTrOxJzApdp6NTp2099NdtLja1bqCpHlic3Q+ino72bqhqtD2JodPeDkWV0KGX3Hw+E6sMyC0xdndj9l9kd7+LeztNo++INncVBN5HTOOvUzZmGYGfX9m6DtXT/Ru0dFRq6dwbu76w6588GU1XY3Zet0Cdn6rs7TXaSsAJRZUCigcDA8JrhA5f+FPR36CmhPYegOmrfetR06lQ3njHX2zQ/YvZdnaFXaNnZ2lbWUKFq1BqBsQDOAG6jqfnNsMwMet7H7M7Svov13Z+m1NumOaXtqDNWcg5UnpyB8pPaPZHZva9aV9p6DT6xK23It9QcKfMZmuEDNrOzdD2jpPoet0dGp0/A7q2sMvHTgzN2X6N9idiuz9mdlaTSOwwXqqAYj39Z0oQCLG6skBSyHkY6iMhAV+S3Fu5OW6nuzzBDUilVqYA9QKzzGwgKPdEqTUxK9D3Z4hin1vyJ9b635M8/ZHQgKBqUYFTAYx/sz0ldlG3b3BxnOO7MfCAvczDailfaRjEYqhVCjoIQgTCEJAQhCBEJMJREJMIEQkwgRCTCBEmEJAQhCAQhCAQhCAQhCAQhCAQhCAQhCAQhCAQhIgTCRCUE4fpV/7DTn9b/QzuTielCb9JQP8Axf6GSjzAYCMFmJrHZqvVuUkETBbVbWSrIePGZllWzD1tEdVeoODOaLPCT3s11Z7OwHRz4Q7vniY9HX31mN3PWdZdKcdcznfDpLrKCB4wLYiO1A2m9YcEzlNrrcYzNTh2ZvPHdD5Eq12PGcEdpXr45ED2gznJ4Mvt1PcjufSBnrD6RzOTVZqG9ZULTq6PT2XKCw4mOUxqXVhZzmMFg84x+zr0GQuQZnIVGw3B9sx4rZ62Ri3YHWZ1ZemZLMoHWTF019SQOCTBbjYwUdTMLalVbB8ZI1C0sLW4A8fKXqdnepK91hpl1Fq1v6omEdrqbzUTxjOeki3UrcNu8BvzTMThd8tdoz6jWo92xc5zjM0m3uky5II8Jyq9UtOqcXgFlPWZe0u1Wv1CtU2FE69N8OXeTy9ANcjDDKAvmZCsjNvQ/Azyr3W3DbvIOfOdjS6oJXWpGSByZOXp5Djz18L0mjstqLq+c8gZ5PM6TJfo8BCc5yMdG8gft5itHVXo+1BUUfuDaN2GG5U8evGY/Va1btU1dA21hyFsI9YgH1fsnTltrcyRsW6tNX3y2uo3YK7sN85qTVm8sLQHZ2xh+Q/lkzkalRXqgd20Gk2X5Pj4Y+ydLs7TP2heumW1HLqXznpgZH2iceXCTy68ee+CT2Xo2vuvYPYLBnujwVYeR8RHVH8bU/SQbaNQ4NV+FylKqpPTrzj+c0JpNZb/AJfeMvIZVPSbezNVT2VrrLW0wtF6Ycnhhx0M9Ppevnjk83q+hvniZ6Nd12V2Zpu073Be1WUnad9mSAoBzjHvnb7V7RpotW5dQTdQ6N9HBwCDwQevvz4YitF2NotQ9mspu31msV10MPydR68D2GV0GhN9Gv0yaE6EMuK9Y4DM56EgeA6/OejZfLx2WeDu1LatdpEs0ugbtAXjb+TfAXzyfDE8prqeyuw2q1Tdia3vzYAj2agMoYc8dcz0vYvYT9naC7TB8WEYJqsIW3ByG9mehnNv7TVe2LKtVXt0+e6GlSretjDksSRxgkcgTU/pD+xe0tT2Zp9bbqq7bNAWFunsYA+qwyw9sjtftTU6mqteyaVS2w5r7v1i2efWyvE3dk06ftfsUadHq21MUIGG2g8n3f8AKY/SLX6rsU0J2cgXKEsG6YGPW/nE+T8F9gW9t6V79Hq9NvLZBdEALPjz8QBM/pXT2noaF1VesdESsB1rpGwN0yD4ZkL6Y6t73Hf6UaTgLyVsOR4H355m3WajQa7s/PaHay11ZFiLUe8wBxhjj1uRmXzKmvmvfavU3KbXazLcbueZ9K9Fe3bdLRpez+0u8G8iut7SMq2M7fd5eM4NWg7N1lhfTdo236eotayCnD48TnoDnpmdnTdk026lRqw7aev1lpJ3vZwMMSOjf+kvKzF216TtfsSntauut2dO6begqO07h5+yeYPpdr/R278Xdsqur1CgnNNgOMn1Qx8JHpZ6YW9nbuyuzFZNW/8AtLMYKA9AB4H+U8BbZcNeD2hU5YMGsU8M48jM8ZbPLXWPpHZ+rFnaS9o6/th3QoyVacID3jsvIC+IHgT1l/xno31NC1WL2wyI9j02IGZAMeqAOMj4ATxPo/2hX2JrW135KzUkfkFdcitj0OfDEX2n2itmiS+i498XIexfVLHqScDofAeyOvlYntz0ou7VDUtRXpUQthKvLwU+wTn9mvdfRd2fpgRbqWX19+1QozkH2HInOJZ2yTkk8kzW+v8AyKaapWroABdN3128TnHT2TefhvDq6b+x9Sra3ShmNZZKrOnPQyTr9RrKHo9VXDd6GBwTgYKjHs8PZDX9pnV9n11OqtduybATnaBgLj7pzUsatw6HDKcgwSb5fp38Hxz6A9inOf8AVh/Mz0U83+Dw5/B/2Kf/AOGH8zPRzx35dBCEJFEIQgTCRCBMJEmASZEIEwzIhAtCRCAZhIhCAsFBJIAHjMGo7Y09L92uXfwVRkn4DmK1D3dpaz6Hp3KIozZYPzR7PafD5zp6TRafRV7KKwuerdWY+ZPjO3Xjwm8vn6Z234cw9rajw7P1JH/wH+6H421H7O1P8B/unbhHfh+v+nXl9uJ+NtR+ztT/AAH+6R+NtR+ztV/Af7p3IR34fr/p15fbh/jbUfs7VfwH+6H421H7O1P8B/unchHfh+v+nXl9uH+NtR+ztV/Af7ofjXUfs7VfwH+6dyEd+H6/6deX24f411H7O1X8B/uh+NdR+ztV/Af7p3IR34fr/p15fbh/jXUfs7VfwH+6H411H7O1X8B/unchHfh+v+nXl9uH+NdR+ztV/Af7ofjXUfs7VfwH+6dyEd+H6/6deX24f411H7O1X8B/uh+NdR+ztV/Af7p3IR34fr/p15fbh/jXUfs7VfwH+6H411H7O1X8B/unchHfh+v+nXl9uH+NtR+ztV/Af7ofjbUfs7U/wH+6dyEd+H6/6deX24f421H7O1P8B/uh+NtR+ztT/Af7p3IR34fr/p15fbh/jbUfs7VfwH+6H421H7O1X8B/unchHfh+v+nXl9uH+NtR+ztV/Af7ofjbUfs7VfwH+6dyEd+H6/6deX24f421H7O1X8B/uh+NtR+ztV/Af7p3IR34fr/p15fbh/jbUfs7VfwH+6H421H7O1X8B/unchHfh+v+nXl9uH+NtR+ztV/Af7ofjbUfs7VfwH+6dyEd+H6/6deX24f421H7O1X8B/uk/jbUfs7VfwH+6duEd+H6/wCnXl9uJ+NtR+ztT/Af7ofjbUfs7VfwH+6duEd+H6/6deX24n431H7O1X8B/uh+N9R+ztV/Af7p24R34fr/AKdeX24v431H7O1X8B/uh+N9R+ztT/Af7p2oR34fr/p15fbi/jfUfs7VfwH+6H431H7O1X8B/unahJ34fr/p15fbi/jfUfs7VfwH+6H431H7O1X8B/unahL34fqdeX243441H7O1X8B/uh+ONR+ztV/Af7p2YSd+H6/6deX243441H7O1X8B/uh+ONR+ztV/Af7p2YR34fr/AKdeX243441H7O1X8B/uh+ONR+ztV/Af7p2YR34fr/p15fbjfjjUfs7VfwH+6SO2Lurdn6kDzND/AHTsQjvw/X/Try+3O03a+m1LFd21h1B8Pf4ibs5GREazs/T65Pyq4cfVtXhl9xmLQX3abUNoNUwLryrDgMD0P/XjF48eU3j/APhtlyupK2WJVW1ljqiKMszHAA9pldTqKdHprdTqLBXTShd3booHJM/Nvp9+ETtD0u11lNNtmn7KrbFVCnG8fpP5n2eE5Nvtev8Awn+hnZ1pqu7bqdgcHuUawD4qDMn+mH0H/a1n/wBLb/bPzZCB+lP9MPoP+1rP/pbf7Yf6YfQf9rWf/S2/2z81wgfpT/TD6D/taz/6W3+2H+mH0H/a1n/0tv8AbPzXCB+qeyPT30W7ctFWg7Zoe1uldma2PuDYnoZ+NQSCCDgjxn138FP4TNSutp9Hu3NQ11Np2aXUWHLI3gpPiD0ED7bCEWxLuUUkAfWI/lILNainBPPkOZHej9F/3DLKqoMKAB7JMCnej9Cz9ww70foWfuGXhAp3o/Qs/cMO+XxDj3qZeECFYMMqQR7JMo1eTuT1X8/P3yUbeucYI4I8jAtCEIBDMJEonMJEIEwkQgTCRCAQhCAQhCAQhCATl9vFRp6txwN/9J1J5z01sars3Tspwe+/oYs3wbhVNqqNobiWN9TkqcTylWtvU5DnMeNXqAe8zjH2zHtr7kdDXaetLiduARkTDbtRAQevWZ7dfbe2GfMoC2R3nwz4zrONk8uN5S3w2aO3GoXB8Z1n7YSshcEnxPlPPuttZFijGPETLZqbd2SxzF4TkTn1epu1VOupKuC3uE49uiJOEfaPDdMul7VtrcdOmMTTZfZbh1VgSfAdJOt4r2nJq7M0CFmGoTjwjNX2BuG7S5J8jNnZpLgBxz5t4zsVuq8cczly58pXbjwljz/Z1Wo0RP0kKuR0nc0T1KuUwMmZu1HpXaXOD7BMvejaHq9ZFGJi/wAvLU/j4eiS+tm2ZGfKYe1OzK9TUz1jFmOMHGZg0lxFhIJJ45PjO0lm5ACeZz88a34ryY7L143neMqM43Tn3ajW1V7mVgAcEmexuGzPHB6zl6h6WR0vUEA5UTrx578ufLhnw4WqvtNaXBDgDn2RB7R7xNrkzurV3tWPzfKcjtLsVg1ltJ6jKoD1nXjeN8Vz5SzzGW3WA3AqZo+mMUHA3DxE4/0XVK+O6fPujqRcCVYEMSAJ0vGOc5U225mcls8xDMCczp0aevUZqsr9ZRwSes5Ws09unYtsPd54MTPgu/IFhDZm7Saom1d3TpON9IxLJrMewzV46zOWPGvRbdqjbYCGzwPMeE3L2fXbrFZGWvI2lbOnvPtnS1mge5Tbp2BuU7lHmfKIr7PfVutxSxn6erz/ANYnn2WPb1suVy+1aFCFfqvbVjOOAc8CaOwU7Pr0a1ay5kuLBfVH1B4mdd9IrVBdTp/VBz6352DM6aWqntK092h3N4DO3jyjxZhmXVE1NlfdV1WWIGTaTnpnORNK0FtPc61k3ADHOAw8fjOh9E0iYQqfWUHJIyB5SKkFWqYhG7vd6pK5E5+Pw6bfyyodZoi1a79rqGZRzx1H8o7Slabq9Vd2vbv7tkaq6vcm0854M0367WGpkpvbYB3ZGwcr1wD1k01WLQ2a3yUzyeM5HA+GZrh6nLj8ufqelOfw4Oi9JbaO1tJTX2gbqDYRaXTaozwMZ6Ce0sOk1Wo2tXVZq1rwNxx6jHnBnkdXo+yuza6rzUHWy07m28qMZx4+PjKV+my6a1nXRM+R4uAM/LpxPdP5TeL59l43K9Ro9H2X6PXX3V5o78KprLjAx4ic7Xds6DXqBq3bRsqnYLFUllPj5j7p43X+kvaevvex79gYFQqADavkJyjljliSfaczc4fms69NfZoamrv0RTTr3e3Npzjk5A9nunN1+v0KALo2t1LOPyjXgBN3jtUeHvnJcs+NzE4GBnwE1aDs8aht9zGugHlvP3TRJI7XZPaGp7S0q9kDCUnBtZBtCqDklj7vCej1Ha+l0VN50PNoH5RgT3reAxwQq4+M8nb2rVTp20uhUVU+OBy/sz1PvP2Tn19oXVX94DuBPIbnMl46aNTptUA3aGtrJ71+C7YYnzx1mSxzqNSbXsYcfWPJ4HEfrdbqO0b+91D7jjAAGAJnKYE01pJU5zmQ7O4ALHHlG7ZGyFnIjBWCgA5YZHlHMh2niQUO3pDXZZtWu1q0oREbr4k/EzKeecRxr85BQAYzMtSx+mPwd/8A7fdi/wDyw/mZ6PM85+Dwf/6/7F/+WH8zPRzyX5dRCEJAQhCAZhCEAhCEAhCEAkyIQiYSIQCL1DFNO7DqBGReoUvp3UdcSz5L8M/o+g/F7ag/WvsZifYDgD5CdScv0fcfi40H61FjIR8cj7DOpN+t/wD0rPD/ANY4XYV1hTXVoUBGv1GN5+t+UPSdg6hEwHyrYywxnb75x+xK7LNPrhsrdT2hqMB/D8oZ0To2HGQ+5QCWYjoMeHWcm2hr61faSfAZwcc+2V+k1Zbk+qcHg9fKKt01rkjcCuQVyx4AxxiXNDbDgjcLC48usAfUqFVl6F9rAg5HHlG12pYpZTwDg5GMRZrtfYX2Aq+7A8sS6VlWtJx67ZHyECjapBU7qGO1cjg8y6XK+OoJXdgjwiV01m11JVFZCu1SSM+fPSW7q4MrjZnZtYEnHvgWbU1hQQScruGAekhNUndIzn1mUMcDOJRKLqlAUoSUCtnPGPESv0RwFxtY92EbLEDj3QHNqalYgseMZIHAzJrvFltle0jYcZx1izpm7q5AVG8AD2cYjK62S524Kvg+0HGIAdTUHKknIO0nBwDJ75Nu7PG7b08ekW1DGu1cjLvuH2fdKmi3JUFNneb85OeucQGfSqs4yepA9U8nylW1ShqyvKtkHg5yPZBaGArGR6thY/HP3yvcWrYHUoSHZsHxzAb9Ir2BgScnAAHPygdRV6uCTv5GBmJOlckOdpfcSRuIHPtHujKqDW6N6oCqQQM9SYDLLUrIDZyegAyZU6iv1cEneMrgZzIsR+9Fte0kLtIY4kVUNW6MSDhSD7ycwLWXCu2tNpO/xA6SBqECKWbcTnG1T/KTbWzWVuuPUPIPlFpRbVtZNhYAqQScdcwLDULvbJGzaCCPHOZbv69+zJznGccZ8sxTaaxrRduXvFUAeWec8fGC6VhZyFK792Sx48enSA6u5LSQmTjqccRkTVW9VaqNp9Yk+4ky697kbgmMHOM/CBeEIQCEIQCEIQCEIQCEIQCEIQCEIQCEIQCEIQCEIQCEIQCKI7y1lYnaoHAPWNiiwrtYtwGAwYCu80pbbnndtxzLoKHbCjJ+PEUK1F3e/SRu3Z6cY8pala6GJW0YbJYeZz1gOryGZMkhTxmc3t1NjaTVLwy2isnzVv8AmAZ0q+Wd8EBjxmc3t19/0TTLyz3ByPYvP88D4zr6P/vGOf8A6vJfhl7Vs0X4PjXWxU6+5KWI/RwWI/8Atn52n6H/AAz9l2az8H4srUsdDelrAeWCpP8A90/PE5NjqZ670i9DtF2FpXr+l61tbWqMrPpcafVbsZFTgnOM+PXE8iODPYN6b6XTdj6jR9l9najTnU7N1VusNunpKsGzWhHBJHiTgEwOTq/RDtrRGoXaZM22inC3I3d2EZCvg+oceeOhjR6Eduvqk09enptNlL3pZXqEatkQ4c7wccHrzxOzrvwi1a7X0aq7s269Tq11Op01+pD0uQCNqrtGBkkjOZTXfhBq1OjXSp2ddtTRarSh7dQCx74qdxwgHG3oBznwgcVvQ/tpdFZrO4qNVau4xehaxEOGdBnLKMHkccTb6S+hGs7G7/VaUd/oKa6Xd2sQ2L3iKclQcgZOAcRFvpF2frOxtLp9f2S1+t0WlbS6e9dQUQKSSpZAOSCx8QD4x2u9MV1rdsn6CU/Gmko0w/K57vuynPTnOzpxjMDzEmt2qsWxGKshDKR4ESJKI1jqiAlmOAB4mB+t/R7tFu1PRrs7tF+W1GlSxveVBM31DFa+Z5PxnO9HOz27M9F+zez34ejSV1t7CFGZ0ajmpfMDBkFmbahbBOBnAGSZzuzvSDs7tW8U6K1rX7vvHAQjuucbX/RbOfVPPBnRYEoQrbSRwfKcnsn0c03Y2qs1GmvvL3r/AKz3jbu/sznvG/3uo44xgeAgK1Pa/al3aGs03ZGi0966DaLjfaUNjlQ2xMA84I5PnCr0lRL9YutpahaXpSutVL2uzpu27RnJHPTyk6nsftKrtDV6rsntGnTLrtpvW6g2FXC7d6YYc4A4ORxMmv8AQ861rLX1i22m+m+s31bgWSs1neARnIYnjGDA6FvpN2ZVo69Xuvepw5Pd6d2NYQ4beAPVweuY7TduaHV9ovoNM7221qGcrWxRQVDDLYxyDOBqvQi6/RJpU1mmqQ12rbUunYVbnOd6qH+sOmWJna7E7FPY/f51Au74VD6m3GytU8/HbmB1ZT6t/wDxLn5f+svKdb/+FcfP/wBIF4QhAiEISghCEAhCEAhCEAhCEAhCEAkSYQInl/T1tvZOnP8A4/8A/aZ6ieX9PgG7J0wJwO//AP7TLPlnl8PCrqcHB4msPdZVwrFPPExPpWBDJgr7Z1tBfsUqxzkYx4CdK4zz8p7C01eq12L/AKijznpdX2XptQhRQAMfKeXvt7hyaDg+OJq0fbNmcWOQMYwZz5ceVux048uM8VbXaazs1Q62C2vowx0E5h7nU3hgNo8QZr1OrZtwNm4E8jzmNlqBynB8pvj/AGxyzfDQuk073jYpUe+dvT3LUuwdPH2Ti02rvUZ6dY+x2zuUmTlNXjcdS1mOXr4bHGDMydpaitgr5znn3TLVrLEIyZsbub0yThiOs59c+XTt9M3aGpu1BAViMfbI0ersQ923PHOJn1KMj9c4laCaX356+c11mM9rr0WlR1rFikbSfsmq3WbMEECcFu2WrXYqADxmP6e43FnJz4Tl7drr7kj1B162LhgB/WYtUyWt4cTgtr2KBFYgZzLpqrGU5bMs9PEvqa3Nc1Z2g/bHG9GCvsG5R1JnIFxPU8ywsJbAJl6JObt0auqwnvFUMZnt0lWotBU7B/uznBnBHtmyiwrjJk658Ndta6Oy7q7PyTiys9VYS/a2iVlBRACRhgfLzhV2j3eBkYk67VjUaclT62Jj+WteMeQ7Q7IWk7qXB81PWc5tOwJyDxO7qCSSXPMzbAzjieuW48tk1zRa7bXFeFxzLNpCzNdpcKxHrAMQDEdma830sl+EcHCjGA02aPUVG10yNy9U8T7p4rLxfSnKcowuEZ+9e0uyrzk9JzNRUbnd9PkMo454M7baTTPezISrA8Lngj4yqUrWRuABPBA6DE68eUjlylpdSH6MA6brFHq+0y2mrsSrdY5UsQFXPjLi1DQwrDb1HVfH4SjXPfYu6o5VldccA48I+U3DmDI1mKwfHdggAYxH6O1FsBe/ZkENvUlfsiL7O0dbRkKpXPNZ4A5k6LS2MpW+0pYOdo8piyZ5dJbvgyz6KjWaXV1U26a5iO9Xwz/11nku3vRu7sm0umbNMx9SweA9s9d3DbWU1qy5wywZiKTpbXPdY4DDIHs9036fO8LsY9X056k8/L5uapXYRPUdp+jdlOb9Mu+s87Rzj3ThmjJxjpPocOfHlNj5fPhz4XKz0pUHzaGKgZwviYXWPaRngAYCjgARzVbZQp7Jtz7MpWRiaGSU2Hylxqci1XBzJIzGbYYg7FbZIWX2yQsGllZBX1cRu2G0QaQyShrmrbxIKjyksanN+ifwfDHoD2MP/wCGH8zPRTz/AKAjHoJ2P/8ALD+ZnoJ4b817J8CEISKIQhAIQhAIQhAIQhCiEIQghCEAhCEK5dwt7L1v0ulDZU/Fta9SPZ7R9s62m1dGsqFunsDr446g+RHhKMoZSrDIPgZgu7Ipe3vamaqz9JCQfmJ13jzn8vn7Yyz4dfGOkmcQ9na7w7T1AH/xP+Uj8Xa/9qaj98f2x7fH9jtfp3ITh/i7X/tTUfvj+2H4u1/7U1H74/tj2+P7Ha/TuQnD/F2v/amo/fH9sPxdr/2pqP3x/bHt8f2O1+nchOJ+Ltf+09R++P7Yfi7X/tTUfvj+2Pb4/sdr9O3CcT8Xa/8Aamo/fH9sPxdr/wBqaj98f2x7fH9jtfp24Tifi7X/ALU1H74/th+Ltf8AtTUfvj+2Pb4/sdr9O3CcT8Xa/wDamo/fH9sPxdr/ANqaj98f2x7fH9jtfp24Tifi7X/tTUfvj+2H4u1/7U1H74/tj2+P7Ha/TtwnE/F2v/amo/fH9sPxdr/2pqP3x/bHt8f2O1+nbhOJ+Ltf+1NR++P7Yfi7X/tPUfvj+2Pb4/sdr9O3CcT8Xa/9p6j98f2w/F2v/amo/fH9snt8f2O1+nbhOJ+Ltf8AtTUfvj+2H4u1/wC1NR++P7Zfb4/sdr9O3CcT8Xa/9qaj98f2w/F2v/amo/fH9se3x/Y7X6duE4n4u1/7U1H74/th+Ltf+1NR++P7Y9vj+x2v07cJxPxdr/2pqP3x/bD8Xa/9qaj98f2x7fH9jtfp24Tifi7X/tTUfvj+2H4u1/7U1H74/tj2+P7Ha/TtwnE/F2v/AGpqP3x/bD8Xa/8Aaeo/fH9se3x/Y7X6duE4n4u1/wC09R++P7Yfi7X/ALT1H74/tj2+P7Ha/TtwnE/F2v8A2nqP3x/bD8Xa/wDaeo/fH9se3x/Y7X6duE4n4u1/7U1H74/th+Ltf+1NR++P7Y9vj+x2v07cJxPxdr/2pqP3x/bD8Xa/9qaj98f2x7fH9jtfp24Tifi7X/tTUfvj+2H4u1/7T1H74/tj2+P7Ha/TtwnE/F2v/aeo/fH9sPxdr/2nqP3x/bHt8f2O1+nbhOJ+Ltf+09R++P7Yfi7XftTUfxB/bHt8f2O1+nbhOJ+Ldd+1NR/EH9sn8W679p6j+IP7Y9vj+x2v07MJxvxbrv2nqP4g/tkjszWnhu09QR/8T/lJ04/sdr9OjrNdp9DXvufBP1UHLMfIDxmDQ026vVNr9Su0nhEznaPAf1Ptl9N2Pp6LDY+bLD1ZiST8TzOgAAMAYEXlx4zOP/6Zbdper0lGu0d2k1NYspvQpYh6EEYM/NHp36Adoeh3aLsK3u7Nsb8hqQMgD9FvI/zn6clL6adTS1N9SW1OMMjqGBHtBnJt+OYT9La/8EvoZr7TaeyzQx5I09rIPl0mT/Qv6Gf921f/ANSYH50hP0X/AKF/Qz/u2r/+pMP9C/oZ/wB21f8A9SYH50hP0X/oX9DP+7av/wCpMP8AQv6Gf921f/1JgfnSfVvwU/g21Or19HpB2zp2q0lJD6amwYNreDEfojr7Z9K7H/Bx6J9iXLdpeya3uU5Wy8mwj3Z4nqIEyhzW5YDKn6wHh7ZaTAFYMMqQR7JMoalJzgg+YOJHd/8AiWfOAyEX3f8A4lnzh3f/AIlnzgMhF93/AOJZ84d0D1dz/wCaBL2AHavrP4CSi7F65J5J8zBVVRhQBJgTIhCAQkQgTIhCAQhmECYSIQJhIhAmEIQCEIQgnl/T1d3ZWnH/AI//APaZ6ied9NK+97NoHldn7DLPlL8PBJuA6xiZB4McNIx5EhqCvWdNccqvd5ycxZrOeDGd4ycYzK8tKzQtTMODn3w7pgeRH0jnmOA3WhR841ZGemojmPG4LNCuFH5SsExJYhj6pwZNXFCQffAWY8TIcZETkhsQaezluSYpxk8GWEhhC6oR59Yp89I7w85RlhCgOY9WCjiVVMwyqsN0Yav9aMVOZCMpHBk5A8ZLFlPUbRAvgRO7MM5mca1Y2E9DILWAcHiSiZMetY6mPg8sFzhjhusKe7UcgEzRqaEB3eBmNqjn1W+E1PMZ/LyWn1a2ZwVsrPIGcGNZ6bra7UcpYvTwIM8xQ9tWV3DE2afUbLAzg48cGW+m3x9V6pD9IO97MOfrZ6H4SwuqzsazDDwnKTVKwBG87RyRzmWsTfUrFtpJwjYJH/KcemO/fXbo7nUcq4Fi+PTMhdMtVoex2rOc56gTm6a1U+s+HQ9V6GdfTWi1dm8lemHGDOfKXi68bOS66ilHcNqdpHIBHJkVoz62l0vA4Ict5eU5+s7Gue5yjKQfq5MzDQ6rSsGdHCr1IPGJZx42eKl5cp8x3dLpbLe0rnr1Csp52NwWPTj4SO0VRdLfgqXqIVwPPPM5/wBMquGwnbkck8j3Sw1FZrFSkA4OO8zz5czPS7p3mYnSKyqTXcWGM7c8n2TNrNBpO0gzadlq1OcEN6pPv8zKB3qtFqWr3oX1sIenlLvqTYpK6RHFjZbA6+3M7SWXY5WyzK89q9BqdI5TUUshHiRxMhrntqtRW6dxeHTbxizniZNZ6Pae5O+0bCtj1rzkfCd+Pr/jk83P/wAffPF5E0nPMju8GdPV6C7RvsurKnwPgfjMZB8p6Jy15eXDPFZmTyEpswZqIJ45lTSSeBNax5ZsQIj+6GcHPwkd0PAGAjEkL44jCuOgk4PGeSeghStpPslW4jXBHJI90UZFfon0C/8AcTsf/wCWH8zPQzz/AKA/+4nY/wD8uP5megnh5fNfQnxBIkwkVEJMIEQkwgRCTDECIScQgRCTCBEIQgEIQgEIQgEIQgEIQhRCEIQQhCAQhJgRCTCBEJMIEQhCAQhJgJ+lVd41YYsy8MAOknv08m+Ux6dc3W/8ZlVucpVlGG58FscEcyK3d+nk3yh36eTfKY/pDAKe6+uAU9bqCcc+XWSbLFD4QMwfbtLeOB04ga+/Tyb5Q79PJvlMrXFWOa/VDbSc85xFtfZ3eRWFYhWGWzwTiBu79PJvlDv08m+UxW3lWdAvODhgc8ge6aVXKg+yAz6Qnk3yk1XV3purbcAcH2GYA9h1zobKym3AQH1gfOP7PGFt/wCOBrkwi6dLVZSjvvLMMk7z98qLwlahhMZJwxAyfaYjvrM93n10LFz7B0/mIGmEzJqyzBFrLdBnnrjPliSmrFjhQn1sY5+fygaIRNmpFVuwr4jnPgfGLXU2bi2z1ML48jMDVCZrNS3dMQu0FW2NnJ49ksmp33bAh25I3YPUfCA+EQb3V7gQuFIC89cj3RY1bsd6plRWWZScYweYGuEynVlSRtLEsdvXoAPITSjb0DYIyM4PhAmEpaXCDZ1zzjrj2RX0jaAMFzyTxg/+sDRCJOow5XbkYOOfISVtdiB3YzgE+t0BgNhE02sxCuPrZwc+RkfSNr2g87CT8MCBohEDUcZZCB58+WY1SxHI28ecC8Jm3OotJsZghwBgDylmufunYLhRnDZ549kDRmTMx1XqqVTO7JHuEZXabGb1cAeJPMgbCRDMKmRCRCJzDMiEomEjMIEwkSYEwkQkFoSsIVMJGYQJhIhCJkyIQqZEJECZEJEInMMyIZgTJkQgTCRCFTIhIgTJlZMCZMrJgTPP+mLbOzqD/wCL/QzvzzPp5ctHZOnssIVBeNzFgMDB8+ssS/Dyw1ODJr1emuZwbkHdnDEn6pjNJVp9Ro++FbFDuxYfrEDoVHljkTk6vs3R1dnmnQ161Hb1tjblNh46nyyR9s1sc8roVvpLxuptRgehDRw0qseCJg7M9EdZVonOrsS+9TvSpThWbwy2M4900XV9oaYUaQBmuDD6Rqu7OytcZz4R2n4TrWxdMFGTL1UAPngzm9pdsXdn2hD2bqrq2GUdFyG6Yxj4zraEprVU6e1WZlDBCcN8pLfBJ5xpWuhsblAHjKX10E4UcSlq31kh62UDzjKa3cAhSRnkzP8Abp/Tj9oumg0tmocZCAkLnG4+Ux9m638YUq401lVhTf3ZGTjOP6T0Y7O0XenUar/WCCD+U+quPADpMOvRO06rbeytV3NVdoNtS4GSp4yR4TU5MXgQtNrtaBU/5LG7KkdR4ecTdXcq5CNjzxxO1pKdTUz6jU6l7iwJWoHKqPDHt9sXpWvsY6zX2NVWy7V07N6qc9T5k8R2OjiZtVNzoQPPEWXcngZnrLdXptHQ1txU6cLlgVyrCYdG3ZPaeoNeiO20oLBVYMEA9OvT4x7mfMPb+q4lbWZA2mNasuM7eZ11OnqsKvWAy8e6XK0YyoABl7p0xwQjr0klyv1p1bUqKkYGZz7a1PBmpdZswoXqPGNWwHoZiu0rbvVMQ9d6eJms1NsdNtUE4zKtrdqkhpxbHuU4YmU76wLjMvSJ3dd+0BYMZkJcp6tOQLD4mNW3HjHU7PAAOWwSQR1HiIMzFuHbH8o1qSRuyMjofOKORzkgzoxjRo9TfXaMMMTu6XtE92FZQS3Ax4TzVWQTg59g8JqrsdASH4zwBMcuMrpw53i9N2Roa+09UVa/uah9awjG33jxmrtiqrT3GnT6lr8DO6pjgzzKdrWUWAMp3D7Zsp1qWtv3bGHlOF9Pl238PRx9TjZj0GiuZdKuWdnxzuM1nXIumO7k4+oTmed02obvHG8uW/NzLWPcoYDew2ngeftnK+lLXWepcaL7agAabmw3RHx6pkNqyBl3rbbwFwciK01lFCqtzHYTyrZ/l0jQ4s1xeutWo6AkDHTrOnwx8+XX0tulvUE2qGK4Kt4e6N7usI1dFqWDn1a+vymPSUaHVVBmFFbt1Rn2k/GM0eiVNcE0oretmKE5ABx1OT4ThXWfC7I9SqXZiG6GxMkeyVBViBuFLEnBUEAeWQY97Eqe4V2Ka6m2k78A+6Zrmp1VQdWsZDwwDdPh5S8bpfAes61DVeEdcfm9fePKcDV9i6qhiUrNtZ5V0GePdPR1aVdEEJs3M31crjHvIjxY9nLJjwbHUTrx9S8b4+HLn6c5zz8vDinzHMq1eMieubQVaq10sHrfAN8/GYdR6N3oS1JNoH5uMN/znp4+rxvy8nL0bPh5vujmBTwAm6zTMjFWQqw4IIwRK9zjqJ1lccxlFIPQRVleOk3FD4CJsTHBl1Mc11IimUjrOg1YB6RT1gnpGpj7/wCgP/uJ2P8A/Lj+ZnoJwfQQY9B+yB//AA4/mZ38TxcvmvocfiIhJkSKIQhAIQhAIQhAISYQIhCEAhCEAhCEAkSYQIhJhAiEmECJMIQCEIQCEIQCEJMCISYQIhCEAhCEDPTWabbN6EgkkFeYwCoKq90+FOQNvQxkIChXp16UN1z0g1dDnLUvnOc4xz842GICjXQX3mls+eIFKCMGlsY29PCNxCAnutOWLGhsnPh/zjNyAY2P8paEBPd0i1rhS3eMu0nHhI0tTVhywxubIHsj4QCUFeBhXcDwAaXhAhVCjAkd2m5m2jcwwT5iWhAoKawwYIAR0gtNakFUAK5x7M9ZeECrVVuSWQEldpz5eUO6Q59Uc4z8OktCAvuKssdg9bIPx6yRVWH3hQGPjLwgUamtySyZJxk+6V+i0HH5MccRsIFGorfqg5OfjLAADAGAJMIFWRXGGGRK9zXgDbwJeECnc17i2wZMk1IxBKg46S0IEBFGMAcZxINaE5KjzloQFmhCoUDC5BI88RmACT4nrCECCikEED1uvtkd1XknYMnrLQgVNVbdVHXMuoC5wMZ6yJMCYSIQJkQhAISIQJhIkwJhIhAmTIzCAZhDMIBCRCBMIQgTDMiECZEIQCGZEIE5hIhAmEiECYSIQJkQhAJMiEC0JEJFWnz/APDEgf0Y0eW241gI4/3Gnv5wPS7RVa3SaTvU39zqBYo8N20j+ssuXWeU2Y8V6PLqaewtOdPU77QBhmxuB8QT4T0Wnorrex6kIa05Yk5zMmqXUJ2fcNIFF2w7M4Az4TiaX0b7fIrt1HbDi0kFirE7PPH/AFiT586fHh7KncBgjkdY1iGHJI/pOHf2FdqbqS/amr7mkD8mlmC5HizDkzg+kPpxpuzy2i7Osa+4AqbMnah/qZmcLyvheXOcZteo0Gh1Om786/tW3Uiw+oSdgrX2Dz9sy6nS9g9jX1WjR2WXqMq67mPHiT5/fPljW9udq9od7qL7mtbgszYwPd5T6Dqe0EoGn0dFrAVacs9gOPD6xz0x7fEzry9O8b8ufH1Jfww9u+nWutoFWi01ukcW43uPWIHUAEcmaL+0u0dT2bV3uspqs1FgVq0PrID4Z8/OePst1Guurey1rdOjdME4HViT48DM7Gj7c1NLntvXpcuhTI02mro6DpuOOBN9JJ4YnO2+W/0m7Tvp7nsWm2xQaTvZm/KMT6q+7OczzWs02m0HYv0OnVCxzepuZN3qPg5zjgAdPjF6n0p13aGpOtNNCDShyjOADz095HgJl7IShqO81mrYCy8Gzk4Kjkk+fjNzhkZvLa+s9mXmzsjSWA+s1K8vxnjrMeo1PaWp1qDs8V90nDOxyGOR4eQH85zuzvSzTdsamzQ6bROmkrq/KWOQFVPb5DE0au9quyXTsxA2nvXbWVB3MW4LeePIzh1svl27bPC2u1ep7TvbSaNql06D1nNg/LYOGwAc7R4/Ked1us7J7Bo1Oo0Ore3Wam3nZZ4g8njoM/dL2jS+jPZ1qVagWO6slewjYp64LfM++eI1/bFmp0SaJAiVKdzlUANjeGT1OJ14+nv/ABzvLHr7fwhr9D+jW1jUWDkW4xt9gPXE7nZvalXaWjS7TOGB61kgOp8iJ8kpetbC1ilgAcDPj4TRodd9HYhyQM5DDqpmr6Uk/is523y+sPqeeDM9lpIzmeU03bmo0xUXMbqz+cevznW0/aen1YxVaC36J4MkjPLY6I1LDgwN+4dJjayLNpB6zWOfZqsO8ciZXUSe/wCPCUawN75cTVCo5zKE46GDNKM3tmk15JWySPDyMPVxjPPlMQses9fgY0OzHqMfymXTTWrUcg7HHyMXYTncRjHXHSakKlArAEeBHUSq1ANtbofGJUsLANgGDuUdR5RvcsU3KSMecTbupYFOAPZNOm1ItXuzwfKKsUrtZSAXJHiJ1dHr2UNn1goyCTyJz7lRHDbQQZFrKQXVceSiZslb428XUo7TIvexMtvGCD098vRez6l2NqooHrcdcf1nFp1RQA44z8oy12tUDOR1EzeDc5uvpSmrRmvP0c7jt5yD7TOhptdpFXuGJVgR65bOfj5TzNbNuUO4x4ZM6oSqqrv8LYiD1gOs58+Mb4cnoVpp1uAxViRxn+hiLdAqHdU59U4KE4B90tpjS6ptCo2wEYO04PQiXRkqqdWJZkOc+M822V6sli1HkjvuXko31hOhuVqVZigDeLcGYr9HVf3bl2S1eA4PKytve12LUxU3BcoTyto/oZm/yWTq3nTiwh1XnHBJ6TNZdqdHjeu5OnB6SV7QSyzugprbOM5xGCgWWd4lh3dGUnGfhLLZ/wCzPLjL8FN9C1de631z4/8AIznarsytmLaZyV/Rfj7Z1D2e9eXpZEB5KkeqfulLau6UlkYY8eqn3GduHqfVcOfpfcedspat9roQfbEPUDzPSp3WoUbwGXxBir+yNPac6e01/wC64yPnPRPUn5ea+lfw801G7iLbS4PSdm7QW6c4dOPBhyD8YnuVB9YZPlOnZy62fL7F6FLt9DOyx5UD+ZncnH9EMH0T7Ox+p/qZ2Z5r8vZPiIhJhIqIQhiAQhCAQhCAQhCAQhCAQhCASJMIEQkwgRCTCBEJMIEScQhAIQhAIQhiAQhiTAiEmECISZEAhCECISYQIhJhAiEmECISYQIkwhAJEknAyZAZW6MD7jAISYQIhJkEgdTiAQgSB1OIQCEIQCEIQCEIEgDJOBAiEmECIQhAIQhAIQhAIQhAIQhAJMiEAhCEAhCTAiTCEAhCEAhCEAhCEAhCEAkyIQJhIhAIQhAIQhAIQhAIQhAISIQCTIkwCEIQCTIhAmeV9P8AW2aDszR3V2BG+lAcnAPqtxPUzwn4W7BX6OaQldwOsA/+xpM3wsueXIr9LNFeO51SpUx8W5T75r0+toNW2vXUu3B7ysEKSOSSfL/rxny5rzxhvV/lAam6vPd27dwwcHhvfNz005co9T6Q+mbvrqqtMVfQ1t6yAkd/x4+zM8Tfqmvv7x+sea69QAHDVOvlyPhF29n2gZqdbB8jPVw68Xl58eV8ur2drqLNfS17saNLUXs3HAbHJAHtOBNvZfah19/afaWtsIC1OyF7MKp/NHt9gE8zWbq37oIFd+DvEpqgiWipLAyqMFgMDMvWViWx1Owb61suv1eosrprTc3dnlieNvxh2n6QazV6QUajcNxBrGcLWn6IH9ZxN2CQCdsuN1jF7GJAHUma6wbiE02jqse9jfY/eCsrlAOm4+ZmmlDX2fbqLt5rsyHfABYEjAXPicZ4nKrAusNl9m1VGT5n2CO7Q7Tv7QevvMBal2VovAUf9eMWDudm65dbedGA2i7MqQvYifWfA6sfHmbn7XtoqXXdo377EXbp9N9XK46t5Z+eJ5FLnFTIHwG6mJssZySzFiTkknJMz0iy1o7R7S1PaVos1Lg44VVGAo8gPATHiT4SVPhNzwF45keMuw9bEjbDWtGm1jUqK2O5PIzapVgHUso6g9MTn1Kh9Z+g6DzjXvFiF7SSAMVoOhP3TFhOTsUekFmjuWrUuL6/MfWE6o7V0lzeozIhGQbP+U8UVLEu3XxgLrEPquw+MmHivdI4sXdWwZfMcySWHnPErrL8Ed4wz5HEr31uci2wf+Yy4zeL2jWEShsnlae1dZR/mlx5PzOjR25Q6gXBq28SBkSsXjWK/Tq67kYEjrFr+TUo3T2xAt7zlus01MLlC2D3NOXw9Gb8BLNqgYMYbG3cDHmD0mewMgweQOhk1W8DdKw1i2tqjWxHPnMwrNbgt4dCJfYCpwYsl6xjG5fKFrZUyajCvww6HPWXaop7QZjUZXKn3R+n1PrgWdfA+cjcs/K40mcshyD1BljpUAC7yCR0mrSsrOSApI/MbgTS/wBGtZUZApPQjwmLyrc4xzaKkIwxO4ZzNGnNgJCPgHqNvX2TQyNWXK1hgjAEAZyPMTdp9Mz7fU72s9TjaVPlMcueNceLHpy1dq7q2THUDOflOxVrtO94LFQCOWdTxx0jquzGvtKqoJWsuCT4D2xfanZ9emsZWtBKIDgEccZGZwvLjyuO8l4xaq2q2sol2N7A8dQTH2sUChWHe4IDHnHhmcmm5Ks2IGJPQEcTs0XV6qkcYdeOkxynXy3xvZiNNlnd12FVuT6p8LB75ZNVbVqQrIV3cDIxz5TfrNOtldYqYV7T9Zh0mDuO+YK5wyHHxHiJePKWeWeUsvh101jd2Bt2nrv8vZiFt42ZKnDeKjMka7S6Hs6zSjSZ1NgOHPIUeftM5a6xqlZQp3ZyADMceO34dLyyZTLnrRtxQBPMeEbUcLkFXU9PPExHUFzuxgnqMcGTU4RhhgueqnoZ3nw81nnXRWxD6rD1fbzMz6HS6n6oapvYeDFnW1oQty7CfHwmirUaZz6ti5HnxL5nwzkvy+l+i1XcejOhqznbXjPxM605vo9/+gaP/wCH/WdKDEQk4hAjEJMIEQk4hAiEmECISYSiIQhiASMSYSCMQkwgRCTCBEJMJREMSYSAhCEAhCTAiEmECIQhiAQhCAQhCAQhCBGIYkwgRDEmECMQxJhKCEIQCEIQIIBGCMg+BmPB09TWqm0iw5AGNwJm2QVDYyAcHIzAxE2rYyb7GdQmMDgnxzL6c3m894TjnIIOOvGPCasDJOOTCBlV7jrQMOEyQc5xjHHhiBV1vsID+tYh8SMeM1QgYW75qsDvDbkEhgdoOf8ArpJZtQSmC44HUH62ec4H/KbYQE0q5Vy7Nksep6DPGJmUWpSqjvgQh24BPr58fZ09k3wgZ9UbAqlC3tCg8/ERYbUd+SQ2M8LzyMe7GZshAw1G92CsbAhZeec9Dnkj3QcWPVap70uVYEY9X2Ym6EBNe5LHRi7Lu9Unnw842TDECIQhAIQkwIhJkQCEIQCEIQCEIQDEIQgEIQgEJMIBCEIBCEIBCEIBCEIBIkyIBCEIBCEIBCEIBCEIBCEIBIkwgRCEIEwkQgTCRJgE+ffhlcp6L6MggH6YOv8AwNPoM+c/hsbb6KaE/wD8cv8A+DzXH/2icvh8f+nVhSLEZW9nMkMti76yCPGZVBZeQCv8pTJqfg9fHwM9OOHbW9LGwMMPdGLqWXrMItUgZUqf5xiW7ieenlLh2xtN+8YJzM1ulRxms7T5HpF7hnJyIzvFK8MfeInhm3WOyt6jhlxK7puDkrglXX2xVunVxvq481+6blRmJkgZkbTnEsOJUTiVaRuIPWBMCQfCHQZlQcQOTC4nJY8c4kE4lgNqZPjFk5MLAWJ4jkTI3PnAlEUDkzRuU17c8yJb9Ek7hxwJTbzLMMHykZEgnGJY4wMReeeTLZwIRJr48jKGth7pbp1kFoWaRkiNW7AAmTJEsGM5u3V0F1C+PSBwfWQ4PlMIsEbXbiGbK302FeD18Jpwti54DdZiqG8ZVlz5EzTWzKfXX4yUhlNALEjjzX9L3St9OV3KDjoeORH1qOCc4PlNRrUjDNtJ5DYz85nsvXY5em1D1thjkTq6c1qpt3BkBHtwfKZn06ZJ/O8BjIMzA6imzdWOM8+2Wzsk3i9LXcllQJrK17wSAcHjy9k7L9u6Oo7m0IZMfUD/AJ3gZ5LS6vfxg7scrumxkqtKjfg+/wCyebl6ct8vTx53PDq67tpG05r0Wm7neMO5bJ+E4lbNc77mZiTk58/OdNdNSmBudQME8bsyl2m2tuodHUncM8HHl7ZnjePHxGuW3yjTVo4TFi8nGGGOZ06++qZlymNvDA4xOdVs78LYijeeEHOD5+wxt7tph31O6xG9RifDHhJy8+Flx0RqnoUd6m4HqZi1VqWWLZSzD2H+UouvGQqMShGGVjk9JlUFWZck5JIB8o48M8reetdV1jWAM+QBgAnOB7I2woHyGGQfCZ9OtZcG8MB0BBwZuqo02pUj1kcdDnJltxJ5YbdS+4/lDk+Bgl7D1bCPZuEi1e7OGCvWejDwMhLAU22IuzrwJr8Oe3Wh6e+rAZVYZ4IPMBQal4Hq+Riq7DWc1nIx08o1NfvBFqEHHBEzd/DUkr636KHPot2ecY/Jf1M688t6A9q16zsQaIuDdpTgjzU9DPUzTIhCEAhCTAiEmECISYQiIQhAIYhCAYhCEAhCEAhCEAhCEAhCEAhCEAhCEAhCEoIQhICEIQCEIQCEISgkSYQIhJkSAhCEAhCEAhCEAhCEoIQhAiEmECISYQCEIQCEISAhDEIEQkwlEQhCAQhJgRCTCBEJMIEQkyIBCEIBCEIBCEIBCEIBCEIBCEIBCEIBIkyIBCEIBCEIBCEIBCEmBEJMIEQkyIBCEIBCEIEQkyIBCEIBPnX4bP8A3U0X/wA8v/4PPos+O/hr7fpu1ei7DpYM1BN12D9ViMKPln5zfCfyZ5fD5ktmwcyGGecZB8JQn1ekhbtqgYyP5T1PPIt069P5Sdh3ZU4P85IYMMqcnxEASnVQVPnKJ7xnUjkERQdt3BPwlt3ORDI6txmBKvg9TmXNrIc7v+cWUyMqciWXafrQh9am1fWAwehHWFmiuRO8A3L7PCKW3ujxggzbp9UCeHII8D4yW0kjmsCOYeE6z6fTXqee7c+fSYn0llWSy+r4MOhllL4ZwuZfYFHJkJyw9krbYC2BKnm1DngCAAHJlcyCYaxctDdzF+MmRcXLbpBOOkoeCOZPrE8QYsPLqZfHn1kLWVEkqcZxIlQZHXqQJXauTuY+4QwOggxizDMiE82vUnMYrDPiIqT0mpUs1vqOACOs0DVWKMsCfCc6lnAz4Zxn2zWtmTtyDjymnK8bGzT65FOCWA8p0qr67Fyrhj+iZxNoZvWGDNFdXd44585LhNdpqq2XeBkg/ERZQnh8ZHTHlKUupUIzYZVzu++aVZiQWC8+ziYbxi2ozs6Nhh7MS1evdbAlqixOhHQzW+mrtQtVw/ivT5GZO73khly3kRjE1MrN7T4dGjtKprNlTM24AKGADD2TZqS9K79mxkJBOM5xPN2V7QwAx5S2n1llZC2lnA8DM30pfMWerZ4ruV6qq3ZS7Hdxt64J8szdVaq6ZtNYchCdynnaT4zFpdRpLai1bEWqvq1svSadEG1dinI3Dr5zjyjrx5M2p0nd3hq36AYI8YyiyuxQtgKhT9fEey1rvKAmvrs3cD2jymd2oFB3DJPJxNS7Gb4rXTp6dQCatRvwfqjriOWir6u+zcPEeUw6RtO9RrTdW+RjPIx5fGbKdT3Xada2Vq6cZXwz7ZiytTkcujqA7xX94cYgaagCHKqeuJu1T0JSbKbRncCa2OcD+omIml7gawLSeBtbjExNrdyMJupVziokDrtHI+MvS1bI9gUtXn1yV5X4zXruzPVDpVs3Z3Dd1nNfTWaYhksVd3gPD3zck5Tw522NXZ/aOr7N7QXVaAesp6qece0eU9xo/wAJWm2BdforEccFquQfgZ4KrV0oTvAZyM+qMfbGNYrnv1XcpH1My+Ybr6H/AKSexQ23udXny2D75f8A0jdjcfkdVk+GwZ/nPmx04sr35Az7cwfTAFWbqfHwjTy+mr+EDshulWp/cH3xi+nXZbHHdake9R98+aBs0sxwNvtiq9WyuUszjwAmdtXZH1QemfZx6VX489o++SPTHs8/5V/7o++fOK3urANeSCOhPImurVer66tu4yB4SdquR7z/ABh2f+p1H7o++V/xp2cP8nUfuj754xNTU52hufd0jCFYckE+Yl7VLPp6/wDxr2b+p1H7o++VPpt2b+p1P7o++eQakgZxx5yhrmpWNsey/wAbdm/qdR+6Pvh/jbs79TqP3R988Z3fsk7JTa9n/jXs79RqP3R98n/GfZ36nUfuj754zZLBPZBtex/xn2d+p1H7o++H+M+zv1Oo/dH3zyHdw7uDa9d/jTs79TqP3R98P8a9nfqdR+6PvnkDXiUKQbXsf8bdm/qdT+6PvkH037NH+Tqf3R988aUlCkqdq9p/jrssf5Op/cH3w/x12X+p1P7g++eHNfPSVKxidq91/jrsv9Tqf3B98g+nnZY/ydV+4Pvnhtsoyy4nevdf4+7K/U6r9wffIPp/2SP8jVfuD754UVZlWqjId691/pC7I/Uav9wffI/0idkD/I1f7g++eBauLNXMuRO9fQx+EPsg/wCRq/3B98kfhA7JP+Rqv3B98+eiuXCGMh3r6B/j/sr9Rqv3B98B6fdlH/I1X7g++eB2y4XA6Ri9695/j3sr9Tqv3B98P8e9lfqdV+4PvnhBXmM7rI6Rh3r2/wDj7sr9Rqv3B98qfwg9kD/J1X7g++eJenjpMz0GMh3r3v8ApE7H/Uav9wffKn8I/Yw/yNX+4Pvnz56jF9wxl6xnvyfQj+EzsQdaNZ/DX75X/Sd2H+o1v8NfvnzizTsD0iDT7JesT3OT6cfwn9hj/I1v8Nfvlf8ASj2F+o1v8Nf7p8waomVFOPCXpxT3eT6j/pS7C/Ua3+Gv90P9KXYX/d9d/DX+6fLmqzLrQMR04nu8n04/hS7CH/Z9b/DX+6R/pS7B/Ua3+Gv90+ZHTjylTpwBnHEdOJ7vJ9P/ANKnYP6jW/w1/uh/pU7B/Ua7+Gv90+YfRgTwJP0UDqI6cT3OT6b/AKVewf1Gu/hr/dKn8K/YA60a7+Gv90+XWUKpzjiZnTnJl6Q93k+sn8LPo+vWjXfwl/ukf6XPR3/u+v8A4S/3T49YPWPlFS+3D3eT7N/pb9Hv+76/+Ev90kfhZ9Hz/wBn138Jf7p8XzzGocmPbh7vJ9mT8KvYDnAo1vxrX+6OX8JfYjdKNZ/DX758g06jIwJ06UBHPWZvCL7nJ9RX8IfZDdKNX+4Pvlx+EDsk/wCTqv3B98+bIuJprTgcTPWLPUr6D/j3srGe51P7g++Ub8IXZA/ydV+4PvngXrJGJKaU4jIvfk90fwjdjg4+j6z+GPvkN+EfsdRk6fWfwx988MdIR1HEhdMCeRGQ78nuV/CR2Ox40+t/hr98b/pB7JxnuNWP/IPvnhV0QU5AHuhZpSRxGRO/J7gfhF7HP+Rq/wBwffIb8I3Y6jmjWfwx98+ePSyt06Se53Lgia6xPc5PfH8JvYgH+w1n8NfvkD8J/YZ/yNb/AA1++fNdRpGDEr0iO6KdV5l6cWfd5PqQ/CZ2If8AI1n8Nfvkn8JfYo/yNZ/DX758vRfAiO7sER0h7vJ9Gb8KXYS9dPrv4a/3Sv8ApV7BP/Z9d/CX+6fNraQfCJ7keUvTie7yfTv9KvYI/wCz67+Ev90P9KnYP/d9d/DX+6fMO6XJlWpUciPb4p73J9UH4UOwmOO41v8ADX+6D/hQ7DrYA0a3nx7tf7p8sWsLhpawBlwfhJ7cb924+pr+EzsRhlaNYf8A+Wv3xQ/Cr2CTj6Prh76l/uny2tjW3HTxEixVZ969D19ks9OJfVv4fV3/AAndiIcHT634Vr/dKn8KXYSjnT63+Gv90+Y5VqgDgESjKpWPbh7tfUh+FDsM/wCRrf4a/wB0D+FDsNTg6fW/w1/unywYElgrL15Ee3F92vqX+lHsL9Rrfd3a/wB0q34U+wkCk6fXet0/JL/dPltdYNqkeRzn3St+HOBj1eBHtxPd5PqB/C16PDrp9f8Awl/ukf6XPR7/ALvr/wCEv90+R3VZaII2zXtcU93k+wt+F/0cXk0a/wDhL/dFn8Mno0P+z9ofwl/unx1uRMjoQfKPa4nvcn2v/TR6Mg4+jdo/wV/uh/po9Gf+79o/wV/unxYqjgZHPmIs14PEe1xX3q+2/wCmb0ax/wCz9o/wV/uh/pm9Gv8Au3aP8Ff7p8WroJ6iPGnG3yMe1xT3q+xj8Mvo0TgabtH+Cv8AdNFf4WfR+zpp9ePfUv8AdPjOn02G6czfVTsOTHtcT3uT65/pR7C/Ua3+Gv8AdI/0p9g/qNb/AA1/unyS3jpKodzYk9rie7yfX1/Ch2E3SjW/w1/ukN+FLsJOtGt/hr/dPlCgiRYCR0j2+Ke9yfVP9LHo/u2jT64n/wCEv90v/pT7B/Ua3+Gv90+SJWFOSOZYDnpL7fE97k+tf6Uuwv1Gt/hr/dAfhQ7Cbpp9b/DX+6fJuhmmhQBnEnt8T3eT6gfwo9hL10+u/hr/AHRf+lf0fzjuNd/CX+6fMtTSXQ7Dgzk3K1L5Pj1lnp8T3uT69d+F/wBHaRl9P2hj2VL/AHTOfw2ei4/7P2j/AAV/unxvtBu8rzu6TmqpxJfS4unD1LZtfdf9Nnov/wB37R/gr/dD/TZ6L/8Ad+0f4K/3T4SRgSBxHt8W+1fWPSD8Nz3UPp+wdA9LsMfSNQQSvuUeM+W36m/V6h79VY1ttjFmsY5JMQT68ZnK4m+PGT4TlVdxJAzxLFfLGJXOG56SSfCaZCDZlszUqNdUDxmZOJbvWA9UkQlmrMjI+DkSQC4wPnKG1j9Ykya7TWcgZ8wZTKZh6/VPI9koDnJjGsVlyvHsiiCATCRf7ZZSV6RAaWDEciDDu+dQQeQfOatNq7KVJHroR6ymYA2TnMv3mBjAkxMdEUaPVgtp37qw/mnpMN2mt074sQjyPgYlriMMuQR4iaae1n27LlFi+0SeY1jOZXE3tp6NQN+mcD/cPhMttbVcMuDNanwXjEAc8ASyVPYeTgeU116ZV5aTRmShXcbiT7FmtNMAOmIwFUGFwBKvcEHXmZ1f+rGlR4xFtYPmZRr2bgOceyQLj9X+cJbC2pKjJlRtA5Ye4CNLbjgHEq1ZPlKmuZCM7syDWQm4+fE49Xp1WRnMsRiXq01lnKrx4kyWLqgOOJdHKtmRYqKow2TkyEUu2AMmVK1raWwGOB5zcmqHc92SuCc5I5+c5SbhZtHPM31adssLV4HXzUy3GPMdChNO1OWZmYnjjInSSmxKSxUrWqggnPrZ8B/14TjV2bUWutSx/OJ6eydNNTcaO5LMaSQe7JOAROXLXXhlPruGBgDJ6gxwYMcjAIM5tiuH3VN4fVaOp1RUgWp14zBhmt0ws9ZTgjqMTJZp2VtzITwOVnUKiwB1GRjqvURFtFgs7xHAOOP+c1x5/hz5+n+WVqMKGDlX6jBwRH6TVXVOGcF8dLOhH3ySpvUF1GfHwl6/yCbCM1nx64mrZYxJZXYp02m12L0sKZGCreMy29i3U3MfrV2ZHXp5THg0nfVYQhnRo7Svevu+8Jz1D8/IzlnKfDe8b8q1C/SuazhW8WZeB7Z0tPamqT11QW8esV4MopvuqFYVThM5YZmjSaW6kLctCjI4weefHBmOVlnlrjsvgptDszsOw+JK5BlO7VC22vcfHPAzNqWMEYMWwOD/ALpk7BtLAjkdCARnzklv5W5+FbtW+orClihUD1QJk1FfeKcqAT1m0V1O3HrEcDcYi4uljLt4IHGOIk+k5WuPbpnr6AN7RJrs2L63UdFnV2Duw4qHXkHkRVulrsTcq89duOZ037c8+mdKrLAGVTk+zrLqXRhWMn2nw9k0aXvNM+Hy9RPqzc9NNgBAB8s+MxbjpJsc2phTuqKIwfrx4xNmmK2i0cg+PWdaqutXYOB1yp6R1YrsypIxnB46zHbGuuslSLYMHOVG3cJo2Jt4YkAYBPWSqMM1oAU3HGIabTv+VBXgDOczNbn0S+mfdurYA56E4zL0l63ZXLD3+EL6rnKMgBGMbj4R9emvuUbznjwGZd8eUzz4aarj9UnIHiY40hxlRgzGKmoYk5IPxmyhwAMDA8pNxeulmojgiQE9k6GxbFzFtSV8OJuctcrxxkFZlgmI/ZDZKyTthtjdsgrKF4zKFI7bArKjOUlCk1bJVklSsjJFsk1lItklZZSsqUjynMrsOZULAhtjCpkbTAQyc9JHdeyaNmfCSKzKMwqxJFc0917JcV+yNGZKfMS5qHlNIrk937JBlFYEaqcRvdSRWRIKd2CIp6vZNQEkpuhXOOnBMPownQFQz0kGrEuo5zaQHwmezQgeE7PdwNAI4l0x546UA9IqykDwnoG0ufCZ7dBnOBNTkzjz7VHOI1KhNtuiKnpFrSwPImtZwsacESTUp4xHHg+UjbuHWQJWgdRIsrxzNiV4GJD6cspOOIHLsp38CZ30RPQzo90VbEsa8g8TWo4dmjOcYiH0m0dJ3/o5znBiLtKxOQJZUcE0EniOr0xHM2DTNu+rxNSacEcg8DwltRkpqI5m2kEDmMSjjkRq0EnGOJm1oyvDATdSnqzPVSVAGDNaAjAxMVqLioH2xq1eQkoh8o9Ux1mK2T3YxIGnHXEeQIZA6wENVgRbACaLGEzscmWJpT1AmApXBx4SxbBgWAB56zSM9tKnpMtulBGQAJqssAHWZmvw3Es1nYzvpyvUYi1znBE2G8EeHuiSUz5TUS4Uw9kQ69eJsO3Hsi2CdRKzXOZiCZHeGaLKlYkjrM1tZWbRPecSC3EzlyOMSO88JcNOJ8RKCzHBMWW9so58YwaDYfCAsOOszrbtliwIyOIw03veZPec5mYPzzLEy4mtQs4OJXqYlGwYxWkxdSy+qDMlqbuk1u+1NvnFEAyxKypUSSMSHoDrz1E2oh5I8pCVHPsgcz6ORLJSAMsuZ0jUD4SDRlcYjTGda1KggRgrGJIrKDGJYVsYDKagWz5TSy4XEz0kg4EeWyJFjPZ7pAwpyBLWcyuMAQGo4YiPZVxwOZlVCORLqzbh5SLphpyN2JTGJrVsrgiMTTo4yZNMY0r3eBmhayF6TT3SqOOkXYSBgSboS2R75lu03fAnHM0MxBwYGxUU88zUR5rX6U1sQfsnNZMHrO32i5Z8YnGtwrcmXG+F/BeM8GHd+ZkMQCPbJdx0Mjt5UZMHzll44MozZXiCtKueDABzIwM48pC5JxmWJ2sM85hEgcYgK+MycyAx6Sp5QEOMSShxxLAHwPzhjnyhNUCkH6plscdMS2cHkwg0pl8RKjrNGBKFIWclN0Cc9YFOIbfbC+ED1TJwG58YbCfESNvPWFSoIOQ2DHnUsyhbRux0I6xAUDqZY1g8q3XzkStensq5BbHlGuGQbidw9kwCok9Y+prF+q4wfAyMqtdYTwABKmwvwTxGWVFhgMAYp6XrGMfER4C+RnnAhjPmYHYp9bLGWD5/MwJVVww9sgu3ReJcmRkdIJSyPCQy5HMd3ZZA6iTWMH1hx7Zya3EVdylTBqizno2egibrHfHgAMYE12qXdWY4XA6eUXbWpsIUYX80+cLrDiSpKng4mptOy84yPMSFrDHkRjXZSolWDeOZ0tN2nYA1TN+Tc84HPziK9OpwljbWzmVekocBM54B85nNTa01nFoI+Bx0m0I1jhmsCZPh0MyafS2OuHVhkdZq0yPUy17sg9c9DJSNraaymxR3gXx5EdbpLEr7w7WPiBzmRp7xbYyvYA/QZH2zWCUry5IJ/OPOZytsdpJXOpucNupfaw/NPSb6dXVf+TuQIx49kw63TFLO8p+p1Eolb2p3ioxwcHA6GXJfJ2vG46t2mIIweeikCJXFb93bXgN+cOkVRrbaV2WglR4N1E1Jqq3AYcg+yPM+SzjfMZWresE1AMh52Hxi6rMHarFD+i3Im4JjPdlcn80jiZ7akNmdpXPyE3OTly446Oj7Sto9VmKg8MM9R5ZnpNL2lSmjDIy22WZBUg4SeKRdjbdwdD1XM0UWPp3zVYSnUAnpOfPhK3x5WO/r9QliipFFQGNx59aZaHtTdWoV1J6HnmRp9WtxBNg3DgBuVM2sdti2WVqGH5ynIklzwzeNt1JrdNq2LtPgFOTNVStjbg+J5HMtUKbXW7fnHGMjEe99L6p2NRClAoGeD7czneWtzjjn2U7HburN3PvmAu/ekFcE+IPWdW6kr+UqQE9OJiOnJBYqVbnIAm+Nc+UqtdlhBHBTxB6Rid2h+qwHhz0MtpVqxtYgsRwOkd3T7SVTgdeYqzVWWu1AbHwCekZTTsYqpznlTiL3IKyndc8nJlqmdyUVi+wZHsma1Go+qobI6eWORKvm5chGXA5lAbHCo4xg8TRp7ErtC2ggDqRMWNy6nT1AYVnGG5PmJsX8laBS7Y8PdM9707vyS+Odxl6dZtYEoMDriYstdJZPC+oKqhLKD4GZwpRSACucY8RIv1BtSwGtfWOR7PZH03paMBNns6yyWRLdpyWBBu6rHrbXb9UzK5BTDKVH53kfdIXbW+1Ww3UKYhY1moHkSm2WrsJOG+cawUjIm5ycrxZysqVjivylSs25kFZUxxWUK8zSKQ4livEpDOoKgxbJG5kdRKyQUlSk0FZG2UZtkO7mjZLLWDCMvd4MutfE091Du8RqkiqXFQjQkvtjVJFXslxT7IwCMBxIsKFEg6f2TQGEnIMKxmnEjbiamXMUUGYQrYD0lSpEbthtHjKmlBRLKolwo85bAAgV7sGVanyjVxLyKwWaMMc4mdtFg9J2OPGVKqZdSxwrdBnnET9DdT0noe6U9ZH0ZczU5M9XCXTsDHJpyRgidc6ZQekuunSOx1cRtBu5xzIGgOOk9AKExA0J4Sdl6vPtoto6RbaMHwnfalc8iVelfAS9kvF5xuzh4KYV6DBII4neNQHhI7lT4S9merjjQqOcRtWlXPKzomoeUr3ZB4jVwuvRr58y/wBDUeXxlt/dyO+zxmRQaSBwJXPhJa4hfDMS9pxnEYaLWKjiZzac8y72lhFES4zoYknqcSGAxkGQQZB4msTS2VyCRMzs2eTHs7FvECKsXIzNSM6yX37R75is1JGCJr1FJZfdMNumbace+bkjFoOpYjOZQ6pjxEYccYkBW/RmsNaDqyBjMU2sZWyOsX3e49JJ05z0jF1d9YCM+MBqA48IltOcdIru2Q8ZjCVospJTcJkLENgggjwM1VXY9Vzt9uP5iaLdMlygMOfBlk7Z8t9ZZ4c0t5mUNgPAM0XaSyoEbdy+YmNqSp3Dp5zcuudli/XmStmJTacZzIbcOcZhk5sOMjrKqxBw3Big5AyDz5S27cMGVTwTxLB8HBiEsKnDdPONIB5BkF3PGQcxYsyYbvCKbKtkePhKlbaX5j1C8jzmFLQDialfgEyYsN2gy4XiKD58ZcNjxkVfugQSRK7AOkYHBEgkSKXsA58ZMqzYMjO7xlRUjmG3PMnEg9OIVZeI1VGQekUDxGofOQOUCaauAJmUiNDYExWjLHA4mcuSxHWXCPYcjpFvXZW25lOPOWJSLnwSYh33DJmm2o2pmtS2Os57o5sKqrZ901GayatwxIxyJydRVlszr2U2MxDoR5HEy30EDnmbOPLK5RHHtEjd6wyJoNWCZQ054xM49M5QnGOPAyuNpjHU5lCuTkQ3KkEsRgyznjAPMhUPiJYkYxCKAsB1lt0oeB5yygkQtX3nwkhs8ZlcEHHhIO3r4yM5Fyy49shSfOQNpkt5YhAXwcS28npFgEEyBxzC5DC3PEqHz4QBBlSD1AgkMDqffIsGRmL9sN2TBg5zLE4xiSeeglDwcwq4cufdL94Afq5iskHI8YZ9XHjBhwtBzgy41BwFJHumMEqZYkYyOsidWotW4O5RnwMXgfpZiu8JGJUk5zB1P6DMoXGeJHGM75BQv06ykjoaessuwqevHtjG0T79oRsmbdH3K3I1qYUMOR19869401dNH0Nw6cltx9bOes8/K5WuMljgLpLHoLNsG0Z+AEQtAtTIHPhNzobSSQOc5xxmUrr7s48zxKlsZalO7bj2YMfd2eUfbZX3dg5x5zbVolcM/q+oM8nwm5hV+LkRnV9SF8vE9PkJm2ytTjMeZuR0bFgx4gzRUWB3A8HxnV/FdnaOi1Nq7ydMm45XAz4zihiCK8cdDNzOTF3jfLoLZbUTYH3My458PdLvU2sItDhSvABH1pmAasZzlfER6MHTKZBHTnkSdWux9ejNhDK4LjghukebLQdlwC4+rxDRPXWCWJ65AA5zLai2q0gkhWA9855dbnLIBeqnum2hT0LdD7pAvtrV1psKA5xjkc+MzsAx2qfHkGNrrHTnj2zXWJedpNSO6tvKEk8YPJEz3NfpWDI5XPQ9QZvShUbPUnjpLW0G9fWxg8GajFtxTTa5LsVsuyw/KaC79GOQPAzEmlaiwlc485tQCypeu4Dn2yXjPw1x52+Kq1a43gHOORJAwASRnwz4xqKDg/bJepWGMYbwIEjVZz61nqPsfPHtm6jXWUqamBXPJI6TPtK4BK46EMODLqyFdjck5+sevuMlmpK6VVhNpfTYU4zzzkzbprL1fdbWQviQ3E4Cs1F2A59gJ4mh9TbbhNxTPOfAzF4L2el72vYdjgnyBiK7Ge3JJGOoxOZSFSou9nJ+2dXRijUJ3p1YWxAcK3E52dW5byNFa3MQmCVGfd7ZJAVSSTjbyczML0H5Tbkr+cvBMXqq32C5d+w9CeR7pMXTtHTbr3DUqx52kYzNV1B0zDACsByPKZtB2xboNOaUrQPzh+TjPsmdtVcbd7kjww3jmSzl2/pZeM4/2rbq7Wclei9fMzRRYblAYHIOMgzHdcQhCJxnJPn/AMomnUWJuXoH9nSdc2OO2Xy66s9bYIzg4ImqtCCFeoDf9WY/pOQuWUcAc+Jj1uZmQbgzj6uRkTjddph11NuktUahM713LjoRNlOg75e8rUEdfVM5uotvsOXdgyjoDkAez2TVoe0Nbbiqt0BRemAMj+sxy7ZrpxzWl6rApbaSsperthnJ3EcFh/WK1ettp3V2s1bjGFTBBmSvXvdZstvbuj4Nzg+EknL5W3juHNqGqsCFug88zSmtUDlgM+3iYdRpa7qRczgkHop5BlKtGGIG5iuPtm5eOOdnLXbqvQ9SOR4xjJuXKjPunM03ZmoxwrPWeceUYr26QlH4xjIJ8DE5TfFLxv5jQwxKS30qt1z8zIzW/RgD750nJyvFQysswKyoM25VGIYk5hmEBAkYzCGcSojEleJG6TuxBi4xLdYnfJFhgw4AS2BFbxiSLIDNufGBHtlA8neIXRiSDI3CGRBqS3HWLZ+ZYmLYAwDdxI3mRgYkGaZTulGtx4ycRbpAt3+OkF1XtmdlI6RTBpcNbW1YzxKjVZzzOe+8HxiXdxzzL1TXXGtHTMsusHnOAbnkjUOOhjqnZ6D6WM9ZcaoHo084dW46mWTXHHWOq9npPpI/SkjUc9Z5w6xgODIHaTjzjqd3pDeJU6hZwU7SPiZJ1+R1k6nZ3DajQ3KPGcRdaRyDLnWFhkEgy9U7OszrFMw8JyzrGA5ORKnXhT1lw7Ok/TPjFFfGYfxiD4yfxiPHp7JcTWph5GKfcw5OZB1aFcxJ1Scc5jEtPHtliJkOoBPBjBfmXE049IpsHxlHuB4zEG32yyIc6AjOcYiyxxtJimv4xmIfUBTNYmn2FceZmdkUj3+EBqlIweMxdt6gAhgcyxKo2mB5lfowxiUbV7ZA1WT1mmV/o2BkiHc8zTXaj1jccRN1ybsIenjJrWFPUPDrFtUp6iFtwXnOYr6SG4PWUWbSKwyJVK2q4B48oDVAHGYNqUMuGmd8o+usg0UWDKHBPhENeh4PSKNmOhmerfc2zs7P1DtPkekx2aV6uGUiO75xyrn5xn4w4xauR4y+Yn8a57VbuCMQWg46mbidO/NbjJ/NJkd35nBjScWTu2A5EhQ6nA6eU3d2w9sO7U/WXmOxeDMKwfWEXYpHOOZtNII4MS1Tj2y6zeNZVXJ3D5R28gY8IGrBzyDIbpyPjKzmGLaRxLC6YmZlPskrd4GU10BdJN3Mwd4fAyy2N4xi61vYDKh4nfnxkd5g+YhNaRYZIaZxaCeDmXD4hdP3cRtbg9ZmDgiAfacgzOK3A8zVWoYcznV3gnmaqrhkHMzY1HRrUASt+1xgnrM/fgDOZXvyxyJjGtbtPVXUgC4EVrKtuHRBuJwZSp7C4PgOs2ZDgeyTcq5scnU6M2VghgD5Tz+oRq7Grszmet1QUVs2MsB1nkO0NQLNYWB4xxO3C648ozOg54idjBuk1bgRFsCeZslpNlWRnxmRqyhyBN5sHQ9Yh8ZyeRJXXhysZmZiMCUKt1Jj8oWxnEnuT1HSZde2M4x0Il1HgY3Z7JBXwk07RGMjBlCPLrGbJBQHwhJVcEeIgCccwZSPOVzj2w18rMcL75VTgYxmQTkCQDiFkTuwektu46/CUkdIMS3JzIEkcw2c5hUjjmDHPMjB98kIesIiQTLFSYBcjnrIqnWHjGd3x1i3Ur7oJdBgvswZAOeMSc46CFQSRxjEsG5zyJBYMJWUelKEcQ7wBcH/ANJNT5Q7gOvUeMgqGyeTnw8pzcv+HgK2CPASwrBHUDkeEVWT1A9kZvI6Y4ma01Vq30e0qFKBdpLdeT4TLa7K28cY8B0kMzBsggAdc+MN4sXIx90QtdCvtS38XfRKLj3dpzaoUDnyz1x7JzbNNVaxsXhj144i93cvuRipzxjiWFtjlBvHLAHIlnHPhLyvLxTHrCaXBQs7fnD82L0lRVySw2eORNSoGQlXO72HIlhp81d5u3HoeOkadSwq2cDKnwzL1IqkK6qzZ4zM7q9bZyPZ7YJedu3IVjxkRhvloDVpq8YHdg4znrNd6KEN9DqACAVBnLrtC27QPWB6EcR51efVZSMnwOB8pLFlakpauhLwD3bHjcfGS4YItiqfL2TJ3xWliA2Pzc9BLLrSFyCQvG7H3SKaHZSQ3Q+BjqsHDKQcfZMjWkg7WDr16RtbqvrKQeOcS2pI3NgpuUD24ikfClSMgdPOKXUAHg9esixyMYx8ZltprG4FscE9DLFFZcOh29eJmqvAO1sH3GMTUuON2QedpMlWF2pZUNwGUB69cSPpAchWxg9CPONLmtiLBwRgNiYrEAO+v4jwlllZssbqtcV9Un3COu1mwcHOf0eJyQ+1wzq20nJHiBGWPhtwZSMZGDzGRPLqUa+0VqV8DkkDw8psTUvZizveVGdpbg/CcOl/yW7dtJ5wPOP0+rR3bexX1eoPjMcpGpbHZfUh7RY1ITJwChwJL6iseqzh6yfipnNe+u2zBZu6UcEnmWelUANYsKt9VlPIPkZzyOm10U1NlqMUuVtpwcjLNxx0k0dnai1rEekuysfVGf5zmvorH2XK4fPBweQZN1+qp1KDLKyAlgr5Vgepk/5V/wCx3zp6xo9rVlAOBu8/fE6mi4aLcnqvVnJUcGcurtOmtsWqTk/ES1vben2pVVeURgco65/6Mx15St9uNjTou1ty4sbJHBBHIlrbVB3q4K+BBnKa+ljvrvVWHG7wMubnfCWjLqeq8TpeM+XKcr8OmbWb1gM+7kSA27kZBHhF6bT60urjTl6zwQGlrK7A7MqYVTgFTnB8pnZuN5b5Nq1LVPwxB983jX3ti2lgGxhtvGfhOMutwwFybwPAzo6Z9NchIseoZ6cH5zHP/jXGuwO2NYKkKLUV9gwYlrr9Ra5sw6uMPvX5RVmuVkRjUg2jBNfQ+0ylOtNh/IqrgHld2Jxk/Mjrb90Cy2gqSgFeQgbzPtjnrFjFQpqcc7T4x662uhlL1nJ52npMer7SbUagu1Cr1K7fL+s6ceXK34c+XHjDa7mHquOR4GMNrgZCq32GYk7Q3EtYgCj84LHvracAlc56FZ08ufhY6kF8cqfEcGMS1MDc68+XhMjaii7wO4dM8SdtTZxu56zWsY1sxU+zzlS8QrCpCE3AeRORKLeTyQCPYJZUvFo3yDZE96p8TnyxLj1prYz1q28w3HzlenMjMuplMFh85PeGLzAmEw3vcSv0oLclRzlwxHwx98VuPkJg1V7p2tpKwyKGV+vXw+6XEx2RZ7ZYW+2ZsyQwEitBeV3xRaQDmEphshvzK4zLqkqAGT1lxWIbZNCSsjuwRNBWVwAJdMZrKwJlsQTa4JJEX3BPOJqVHObTlj7JQ6b2Tq9zgdJBqHlLqY5DaciLbT46Cdd6gYpqRLqWOSamU8mJc4M61lHHnMVunBzNSs2MTWYMkXADIMLNOwMz2IyiVGpdSMYBjF1agzlnK9DFtcR1zLg7f0ms+PMU9i9M8zkd+RKnVNnMYO0jVnrwZZmTwnD+lsRznMPphH/rHUdc24OM4i21AB4nKbWnxMr9MyesuI6n0vnrLLrgB16TkHUZPWUa7jOZcMdo68Z5MW+tLDgzhNqXHjFjVuT15jDXcbWEHkxFmrJzk+M5J1bE4Jlu/HXxlxG1tYVbBPEq+q4yGzObZcX6SFvAXaw+IlwarNV85RdaVMyO2TkSoMI6lfaD5xmS2tbdgnHtE5eTJDk9cxiyuidU20lznJmf6Wc4Jx5e2JU5HIMpblj0xA0HVEcNK/SD1BzM2TjmRzKNR1WRiV+kuvQ5EznkSvI8YMavpjQOqJ6zLg4kcwdWg2g8+MYmttrGA5I8m5mTEjmUkdJO1WXwx7uY1e1EOCQMnr4TjYMnmZ6xva79etobqxHuEk6mrOc/PicBCwYEHpGG1lPDH5ydV7Oy1qMcAA8dZCnTtwbdjfMTkLqHHjA2gtyJetZt/p120e9cpbWx8ukz3aDU1jd3DEea8zGLjj1XYfGXTWX1HKWkR/KM/wAahi6HDKw94krcfOOXta8nFuLB5MMxi63SN/tdHW32fyjtfpesv5IW6SXk2XaFyStPd+xWMrnT49V3H2yys3ijeAcw77nhjI2VsCe9C4/SEx2OQ5CtkefnLqTi2tqW243SF1ePrNmYfXPnKNvEa3ODprrMnAYzo6a8Mv1p5nLR9WpdAOTJ4XpY9DrdQaasq/WU0Or3jDHmcZ9Y1igM0totQa9SowSCfCTJieXq63dSMePM11ag8ZHM5+SAr5xgcxuncO5tr+tjHJnKxuVo7SssOiZ68Bh5zwVxs71snBzPbdp6m+nTApWHyOeek8falltrWEcsc8TfD4TfKunsZeG598e1ibcAczO1ZUdZT1hxOmpeMt1W99pzjMSLgeMkTRtzFtSpOcTLpxs+FDWH8PlLoHr43EiSo29ZY2IOsi234Hev14PwkG79Kv4iRvQnAMMjzEiJDoR4j3iGVz1ker5iUJXw5gxfGfKVNIPORKkr4yT0hrLE9x7ZR1RBkmQSw6MBKb8cnDStSUxUVhkS4pBiBfjw4lhdkdJNLORndgeUkKvsi++B6CSWBHlCZfyZtWGF84nvdpxmWFq+IzCdauVyZBUeEjvKzx0lC5zweJFyr49sCuYo2EMOeId/7MQvWrGoZyBKOpByJZbs+OJffmF8wjEsqge+MIDeAkbB5Rq9nUW0JlicePM0JYTWGU8joBKt2VqHXaXUgy6dlWpWEV0B8WJOTOPlNhTak/V6EdQZXvsZG7P9Y+zsq+xVBsqBB+sOsn8UajORcgl8psKNwZSoPvEouoCrs4BGI89h6hm3d9WDjzknsDUk475PnGGxl77vbArHGehx0mqjRauy2pFr3d4xCn9LA6y3+HdQzq3eV+qMdZu0tPaulvVa9YgFaeqC3C5OOJOV5Z4Xj13ycvZQ0eorOv1CJXle9KMDhSf58GYb+0679c1dGRUWO0D6u3z981a3R9odoUmu2/ThTZ3h2jBJxjrMlPYOpqYMuoqyPbMcZy+eVbvLj8Re594KNgcY6cHyxOQ7WUtgjcoOM+InoKuz+0K7Awuobb0z4TLb6Paq+x3e6v1jkgHib47GeV41yn1L4UAg5zhvERJ1djFQSxwcztH0X1LKB3yYHQ5lT6KapwP9YUge2b1hk09j2hnADbeMk8CPLKxIsOzccdJs03o9rdKrLXqa8OCpBwcyrejOtepa21K4U7gfHMxZdbljAli0uV7wtt6MehHnFnVhHP5Tg9McGdg+juuak1tfW2erHrEf4U1JXaNRXjyEsS1mr1BuOF3ZJ8RNiM5PdFMueVlq/RnV1kYvr3A5Bmp+xe0LamR9TUdzBs+IMzZfw1OUc87ltbIIYc4PEsLwxAB5PlOlquye0NZgX30sQAMgYOJmHoxqgeNRWD7SZMv5XtCe8YgLvOM9M9JCMMkK3uB85rT0d1QcMNVVx1k/4f1I66ukY8eZMp2jm2ue9FZJR8cMPCbadA+pqW+objgkoONxHlNH4h1WwK19LYOecx+n0et0ldlSarTbXIYhgTg+Yi9s8EvHfLz5dq7DnIJOOesO8Yq3UY4wPzjOq/YlxOTfVknOcGWHZWobcW1FTBuuUM15Z2OWNU64Bc7RwceE0V9onctTPtULkeydP6Jqd1ebdPhBgDuD6wxjnjnpJt0mouRgbdMpP5y0kGZsqyyIp1bG5bV04uUrneF5+c1d4uqrawDuiRwG8CPGITT6yvaKdVVUEII2VEfD3S+p0Ot123v9XUxUkjbUR/Kc76d10nqRmfTM2qUWesGXKsTgGZ9VobdNbVamCjZHA3DM6H4o1R2j6TX6owoNZ4kX9k6xnqrbWqoLMRtrYY4mpOX2zbxZvxc2awgy1hwAOgMbXpdVRqGrc906DJDGbF7J1iuCNagYDj8ifujzoO02cMddWz4xuNBzj5Rex/Flqv1daKyuWrc7cA7hn+khLSlyixXHeHJKk5jq+yddWrUrrKwrHOBUcAwfsbWu7WtqULE54raTqvZFunYacXCxnUt6u4ckffMr6k0gBgV8t3GZuv0Ov1HdA3VqKvq7aWGJDdl9obSrahT4/wCxMTjfyXlPwrTr9PYmy2zu2bG1iciCaOws3c2VENyCM4MpZ2Rq7cb3TK9D3JBk19k66t96ajnGP9kcx0z4O8/JqVWpZuZSSTjKZ4MsR3biprCEJ5yZP0XtRBkXqpPJxQcmLt0Ovt5e3OfAUGScb+S8p+GxNQEsapXGSOqmCI4GSOAZkTSa6sAKwPHU6c5jg/aOAm8f/TNL1rPaVow2SQoO7oOsYrmlQSDz4E9Jm7ztAFzuUbsdNO2AfOKd9dklm9uRpmly02R1ltVqwSfZKjBbIxxOWPpyfn8dR/qzGQV1pbi8Ln/+HbEnRe8dUspPrDmRuKHn1QTwR4Tls+rUAfSB8NM0YH1pwDeo8/8AVmjpTvHQs1FqLyFJ85QaonPqgEeE55s1avxeCT4jTNiVYa1m4tAOf+7tNTizeTrpeGHPBHURmcicgrrycm5AR/4Jlw/aeP8AaoP/AOQZZxrGupicvW6N37X0mo3LhSQAR0xBbO0jn8sg/wD5Bme8686vTb7RuDNt/Ikc4+2akTXdLCAM5qr2kRn6RWAPOk/fJ2dpZ41Nfxp/5yYOlulhic01dpDn6TV/C/5yAO0v+81fwf8AnGDqr1jwQJxN/aY4+k0/wf8AnA3dpr/2mr+F/wA46juGzwkBszhnUdqgZ+k0fwv+cqdZ2oOupo/hf846o7/WTtE8+df2ov8A2mj+FKfjHtbw1FGP/hR0pr0ewQYDHE84e0+1hn8vR7PyUj8Z9qkYOooz7Ko6VO0d8yjGcE6/tT/vFP8ADlDr+0s/+00/w5rpU7R3WGYpiJxRru02/wC0U/w4HVdpZOdRV/Dl6011mMRZjynOOo7Qbj6TV+5KM2vzzqa/3JrqzrZZt8pjuQESpXWsOdTX+5FmnVnrqU/clkQtqgZnsoB6CafomqI/9pT9yV+g3kc6kZ/4JpGI0kRbVzoHs249dUP3JH4rs8dT/wDZGjmNXiU2Tqnsh+c6n/7JH4mfH+3J/wDJLsMrksgPjK93z1nXPYpB5vb4JKnscZAN7/w42GVyOnB5k4PwnVPYuT/tX/dkjsc9O8s/cjYZXGavMSaDzPQHsX/xX/dh+Isg5tsz5bRHaHWvPdzk9YFD0JnoB2AOD3tgz7BIPYK5wbbP3Y7ROteeFfkZJrX3zvn0erB/2tnyEkejtY/zrPkJe8OtedNQXr0kGrjdziel/wAN1t/nWfIS6+i1RH+3sHwEneHSvLADPMnbz6pnqP8ACdB57+z92H+EaD/n2fIR34nt8nmAdvBgQGOc/Cep/wAI0Z5vt+Qk/wCD9PjPf2/IR7nFenJ5EgAwxmetPofpx11FuPcJU+iOmHPfW/IR7nE9vk8mMQIGOJ6s+iWl697b9kP8JaX9bd9ke5DpyeT4I5gFE9Z/hLS/rbvskj0S0v6637I9zivTk8kyccSo4nsB6J6Xp3tv2Sw9EdGSAbLvsj3OJ05PHqBIIE9qvoZoj/m3D4iW/wAF6D9beT7xHu8T2+TxCrnoMydmT0M9uPQ7QqOLrx7mll9EdGOe+1Gf+KPd4r7fJ4Vq9h5yJXb7Z7lvQ7Qn61l5/wDNI/wboBxvu+ce7xOnJ4hAfCXbjrPaH0S0PI3Wj4iT/hPSd3s32lc54PjJ7nEvp8nh3JAyDF7yZ7tvQ/s48brj/wCaU/wb2cp474/+aPcizhXhSxzLByPGe3Pod2f4i3P/ABQPof2aOnen/wA0e5F614k2E+MrvntD6Jdn44Fuc/pSn+FdAOq2fBo9yJ1eOLmV3Zntf8K9nfo2fvSP8K9nfoWfvx3i9XiiZG6e2/wr2b412j/zSf8ACnZhAxW5PtfEd4uPEBps7OdE1JsfGFUnmer/AMKdm/q7B/55YeivZo/y7Pg8d4Xjri6PtdWvaq5RscYz5RtfeUvg6hTWTg8czsD0U7MHIrs/ek/4c0K8bLcexjM94nSsXbFldnZvqsAVwQ3n5ieZNrk4B6+JntP8OaDG0C0qeo3mL/w12f8AqXx/xGJzkLwrxJ3b8MZdK95IQgkeHnPZr6M9mnk0N+8ZZfRjs3ORp24/3jL7kXpXiXSxVyUYDzI4mdnIPWfQh6N9n7Mdy+D1G84Mg+inZGM/RiT5bjHuRZwfO2uA8YprCTPpa+iXY5AJ0eT/AMRgPRPsfODovtMz7sdZJHzINg5EYtw8UE+lf4T7G6/Qx7smT/hPsYf9iXHnuMnuRc182R63BBXB9ksEXqGHxn0dfRjspD6ujHt5Mt/hrssDJ0q7vI5j3IxZXzYrz4Qwp+txPoh9G+ys8aJc/GH+HOyvDRIfnL7kMr5yaUbo0oyGvngifR/8Pdlj/sCfbJPYHZmP/YEx7QY9yLNfOBdhfqL8pHfHP1R8p9JHo52Vjns+v5GSPRzszGfxdUPgY9yLkfNxqGHRV+Uhr2PUYn01fRvsvx7Nqx7j98G9Heyckfi2sY6cdftk92HV8yFhbjAgWboQOJ9M/wAPdl+HZ1PyMk+j/ZmM/i6n92Pdhj5gTx1590jcZ9M/EHZmTns6kf8AllvxB2YevZ9PH+7HuRXzEk+EtuOMkifTT6P9mYyOz6Cf+GR/h/s0f/0+jH/AY9yGPmQfH5olxaB1WfSz2D2ZjP0Cgf8AlkfiHs7H/wCn0nn9GPciY+bC0dcSe+B8J9HHYXZ2cfi+gf8Akkr2H2ef+wU5/wDhx7kTrHF7xvbJDN4EzoDRVY+r9ssuiqHh8I7RzyueLCODmStjnzzOj9Eq8Bn4yy6SseGfjHaGVzBdZ/vfKW71/HdOmNLX+ifnLDS1ZwUjtDrXNF9mfESqW298zEtyAB9s7A0lRH1JZdJUOqCTtDrXLF1wGct8pIvtPO5vlOr9HqA4QSwoqH5oEdovWuSL7zggvj3S626k8Bm+IM6oSocbRLhK8dBJ2Orlj6W3Rmx7pYLrOMGdT1R0H2SQAfCOx1czZrP0j85YV6rOSxx7501xjrxLYH/Qk7L1czZqs5yce+T3ep8Dz7508Ej4eUsqcdRHY6uUKtX+l9snuNXnIfj3zrbeM7j8obARySI7L1csU6sHrxA06vwPWdVqsgYYgeySKh+mfeTJ2Orl9zqvFoGrUcev/OdUVnOQx48ZfZng2bjJ2OjkLRqiMs4+ct9G1Gfrrn2TonTZPquQPfK/RSD9c/OOx1YV0upx/tFk/Q9UT9dJsbStnIZvduyJIpHAYniOy9WM6LVngOnHjkyy6HVY5tT5zWKFw3Ug+BPSSmnx0GD4R2OrJ9F1Oeba8+0yy6XVZB76vHlmal0mCN2G980ClQT4SdlnFhXR6nHN1QPlnmKto1IuqJuVQhJbOeOJ1RRXkHaMeWYxdPR4oOesnZermgWY/wDa0B+Mkd6Rkar5AzqimvoEU/CWFKeCqPZiOy9XKHfED/Wjz14PEsTYFDDWbx7AZ1Rp0U5RAD7JPdDyHyk7HVxTbkBhq393dmStuAD9KtYN0/JmdZqF5O1eRF/RwcYOMeEvZOrmi5dufpNmD5pLKxYbkvtbzws6Hd4ODxjrgQKnkbuCPHwjsvVgYlSN1t3uCQsZUQnvbWIGcADM19yV53AeJ6ZlW0pcZZiDnOY7JjnjXUZwbrhjqSBLfSaSeLLc+GcAGa/oVbkZJyp4IEG0i792XHsPSNMY31dQfb3lp9qjgfGS2oqUEh7CR4Zm4UbF2ruwecgCL+iHG7LDHI44MamMa6gMVBFqhh1MvZYtY3MLCmcZWbDU/LhmJ8TnEr9HBGNpOeTk8ZjsuMH0ynAG28c49ZDI+l1jIau1T/P3ToNRWCCasmDUV5yawR1yBzL2Ormp2hS5x3N2M4yeI1dUrMqDS2nd454m7ukPTj245EDR0+rkeO2OydWNr1Vto09ljD9AZEWnaGnJO6m1AD1YETphEC4OM+6T6+CCQfh0jTqwvq9Kqg7LMnpkcTHduu1ulvCBaqyeMkls+wTt+qVIbafbBeOARj2CNMYRdUAC9TJnjBUyVu05UkVnI81xmb1IIIwp9uIEDwwvwjTGAFHXI023PTI6yjXVrlTpiCPIZnRIB6gfKG3B6geUaY52+tgCKSM9AV/5wwhUlagwHTAm8qOuV92JXap8F9vEupjlF8kbaRjPOR4+UC6A4NHHnidJkrP5q8SBWgyQijPXMupjmqaWD+qFK+GD1kFVAyQnsGeZ0WQdAoAlWqUn1lBPtE1qY49lgDDNO0ewZlcjGShBPQBDOsakHRAfeJRkAAOFGJdZscoWr+fp2B6YIPMuwUkYrOPHgzoggc9YEA+EupkcvemAO4Yn/hMp3gA5oGcZ68idTukxwoHuxDu0x9UA+0S6mOUGZ+F0zEeZb/nLblHBoZTnpyZ09iHqokd0nTAjTI5o3btraY+wgyAzA4+isw9h6TqGtPAAyorXyGY2pkcprXDn/VXwPaeY1HZhzpmA8s8zolUxzj3Q7tB0Cj3RtMjnHdg5pZfZnJgGIIU6dj7czohEB+qvyk7AvIjVyMAIzzQ2D7ZY4AGNMT8ZuwAJI2g8YOfZGmRgUWFiPo3zaXNb7v8A2cbfE7puAXqAJBVT4DPuk1cYlUk/7IAe1obLQAfo4I8SGm3ap/NHHsk4XGOkauRjC4A/Jrn2SQE/QHE2bR84bR5R5TIxbeSRSCPAmAXjLVKPdNuBjp9kOM8AR5MjJtBHCjMAuf8ALHvmoiGBJ5PDOEOfqLj2Ri1j9WPlLs6IMs6j3nESe0dGhwdVSP8AziMpsPFa/oD5SRWv6K/KZB2z2cTtGuoJ9jiXHaWlbhL62PkGEdavaHsqKM7M4nDs9LeyUDMbFVVOCdpbn4Tp2ag2IQeEYYznGZ4zTehVt72jUdoU0VGwkVr6xIz446R1qzlHpOzvSPR9o9oLpEUq7IWXcuM4+M7JUgeHwngB2O3YXbtGsHaFN1FTEkK/rqvlg9Z6vRekfZupXNmoNHstUiOtLykdPB6Yhg9OszHtbssjjtTS/GzEUe2+zR//AFHTfxBHWp2bsN5cSQD5TJX2porDhdbQ2emLF++aFvrc4FqE9cBhJ1q9ou3AJlhnrK5PnLDPnHU7GqOJYdfOJ3MMcydzdcmZ6r2M90jJxziU3v5mQWaOp3MPx+EMZzKEt5w3N5x1XsnB9sk8cbZTc3QmG5vOOp2i2DjOJBBxwM/GQWI/O+2Rub9KXqnYEMOo598g5EC7Hxldx84607KPknGAYrBLHj4xxJlMk+EvVOyvh4cwGSDxwJbPskbjjoZep2QvP5oEltwI9XjwEM+yWBPsk6nYBfVJOB5SB7MfGTk+ckZjqvYE44bA85BdQMcH2iWJJ8IceQk6rquABkMuYLuwfV5EuOOiiRliMYGJOtNGwk9FHnzAcZwAPfJDEcbeIdY6rqCSP8st7RLqCeqj48SAze6XDN1ksWVOBkAgAnpzAHkgj5ScsfAQ3N7OfDEmLqM8+AhwAcy2Whz4gfKTF0rK7sEgeWfGDtgAbeD4xvwHyk5z4RhrM7Y5wCPfFmwDjaPfNTc9RxKMAeqg+XEqEBifzfjiQzcD1cjOMRsgdenMYiqbm/NHHWM+rg7YdPDEnOPKTGokEHqPslsArkESAWHQCTzjkCTF0kuwONuPf4yptbwX7DNHTwEjHOfOApmYHOPVEjeSpI5Efz04kYwOggI3HO05GektvxznOI3HsGZUerx6vwEBe44J5gSTjg8+yMJ4xKgDwC/KAtmZG6jHsh3jefHjGgDyHyk4GecQOGKwo5X7ZcKvXH2wL4GOIDBPJ+U6OSdi56iTtHhI3BQQf5Q3ZwIFvEeHnLjaemZQEZ8JYeACiFXXjrmXB5wB4SgPH/XMA3hk+cgYPh8JYMsWGyMeflDdx06QG7h0498kAeUTk/WJjVcnkDHthF+cnDZ8pJLcZHMWD0/rDvff7eYDxg9ciG4YxFg5HOSPfJ3HrjjMKaORwskE5z5SinxPGJbf4Z+MKYHAznJklxnAI5i92SR6xx5QVuMZMgZuAPLAiW3qSfWEXuGD6vHnmCtxnBB8swaYH46jEhnxyQR5cdZIOfzhxDdjJYnPlJi6N3GRuJz5SGsYchWPs2wNnOB08TKl931h9sYavvIPQ/ESclhwce+UXB5wM+ww3YY48OuJcNWCn9LMsqgt639ZXcMhjnBPGJYWZwAQOeZMFyFP1SJcDPX5Zi2swwUA8nqBJVstxnp0xjEYunAA+GfZmNA8lx7+YhbAcY6iXS0EEY59vWTF01fdiNBGMYmff7fjLd6Qcl+PlJi60A8ceUNwxnPMQbAfHmQzjjk9cyYaacNzk/CQTwT9sUbgOBz7OknIIBx1lxNWz7IZH5xMpn2nB8RAuoO3PHniXDVsA5I5gQB1zn2iUzkdM5+Ejd4EFePGMTVyq+efLIkEDpjPulQx6kdPCRk4JC49uZcNSdpOSDmTlQcEet7uIvvCFPQgnqTAWAdeMnHWTDVxhSSRge6W6jcB08xILgk84x5yA+QOnX38RhqwHQjOPIwOOvOJVrCAOOPd0kGwMuVYeXulw1Y8n2Y8pDAZAP2Sm8rkge/JkAnO5iMiMTVgq7epxJwOo8Ive6n1sHPskh8jhvhiXE1fYpXBxz45lgoxyR84vdgcnJ9kGfgHPwxGGtC4UeEAVHTA8JmWzA4HHsMneTg/OMNNYgHryJVmGT9glN3PLBiPZiVLkr0HPn4Rhq+B5+6Q2PEknPlFsxXBz0kFjkkZ+cuJpnHh4SCc+Rz7YvOR0wSZXvFGQGE1iauSBnw8oskjqSRJznBxkyhb1iAeZcTRubOOoi2JP1vsg1hVs44iw/5uMy4zasfZ0leSMcSm/rljjPjxJGTyOkuM6tgZyeD5Zklc87ovf5j5HMCwPj7pcNX28k5kY/6zKbuuOYBz1x8ow1c/D5yPZ/WV3jIwM58IZ8cAe8xiatx5/bDGOhzKhtx+spk58Rnj2RhqxPH/ADkgk9P5xbELyScQ3DoM+eM4jDTeQfPPlJ25HjF7sDJBA88yoe3GSg+DRhp4wOuZJxn74hX4GXHuzDfzyB8TGLpxZfE9ZG9ccExXeAdTz5CQXyM9PfLiactjY+rA2nwiVcgZIPwkbgeR1IzwIw1NupFYLO+APIGZL+06CmU1FyH2V5/mI/bc3IcD2ExFmluc4+kEY8cCakjNtYLu0tVt3JryR5GkZi69X2jad3050Xy7sTa2juUhu9QkeYwYtm1Qbb+RAzyczXhjax20vrBi3XPYWHR0GJkbsY0/5ic/7s61motpwDSjZ8d0WmtDqT9EU48M8/OVlzk7E7zlO5Y9ckxtfo+EfL1gAeKuf6CdCjWUHhtI9ZB67ROgmrp2ghHwfEJJa1I4tnYlNoC2am/A6Aljj7Is9gaas+qlr569RPTJajdHIz7JbAP+Yw92Jns31eUPYOnzl9K5z0JcmMTsGjdgVPXnx3meletPzrGHt4ESdNQwyGbn2yzkl415u30c04Jb8oT85VOxauUTT0WnzfIwPnPS/Rk55z/5jKNSrZ24GfMmXUyvP1djaNCO+0ulY+IBM20djdmsuTo0Q+BRzmbLOzlsJI2sT455lG0d6D8mVGOpPjHip/I2jSVaZX+i2PWxA+sxb+cdU3aO/mykp54OTMf0m+rg9y//AJscyj9qNWvKLnww3WTqvZ2lss8VHwlu9I5IwJwR6QVdGQpnxVhn5RqduUtgDeR0yCDJ1Xu7I1FbHAbkQN6DGGB9mZzqu1KbMqu7d4krHJqq2B5XPlJ1Xs2l8Sd4bpz75iLHqV98t361gcHPuziTqvZqOesAeOTiZBa+453Y8+JbvfWxlsDrxxHVezTznGYDA4mU2WbyVZceEk22eanPlGGtBIkE+3mJFpxyAB7xKG0kcI3xjDTi2ehkZ5iw2362Rj2SovU8Aj5Rhp3jmTE94BnJHEjvfIZjDTsjzEN3HTMSLCCcgjHtki0dCp+UmGm7/HgyQfbEiweRHvEkPz1EYun5AgGA56RIsH6Q+UkWc8nrJi6dvGOTILgHrF7x1zDvOev2Qur957Ib+nhKbwTgEQ7zHQ/ZGGmhvDiXDRHejjDCTvx4g+WJmxqVoDSDYQegI84rvcHO7jygbwDtwefLwkxdPD59kkMMZyMTP3vHAJ+EnvZMXTiw84bvYYoP5kQFqYPrc+6MNML8YEoWlWcHx49kW1gz1+yMNXJ9mJGYnvBuk7zwBLiabv5lt+eMczPu+J9ssLAJMXWgNjgmWzECxR459kC4xkE5MmLp+YZA6iKDDoAfjKl13YzmTF0/OIborevTcCYbx04z7JMNNyD0kE+UV3qDxx4DiAsXzjF1fMjMX3gIJHykG1ehIHxjE00mSDkxQsU+UkNuJxGLriqwZeBnwJHWW4HK5x7ogWE8KTgdcDBlzYgBAYqM+AnTHPTS48/DxGYcHA5J9xxEt3ZORubHVQOpkqcHapI97c/KMDQW3BerHy4xGKdvHiOpmbcuMkEE9RzzIJ70ZDMhXnr1jE1sDL5nA6cSdzYzjpMysANpLAkcc5P2y5IYfnYAwcmMNPDMWAGc+YxJNnOMg46nMzVkHLgtwMYzxDOCQc7jg+0RhrTnK7uMeEO9wmDgAdfGZk2oOHxj6wbkS4ssPAcL4ggZjDTzYGYbOntMsHIbOcDpx1imLq2S2a+OoIOfhILKOOfV8PCDWguVK5HxzxLliPA8+I5Eyi1XYNuPPCgD/nJW6wMSqdByTz/0Yw0/6QufVySfDxlt2GxnJ8vOZ85Ysx9bAPAl99hAwAflmDTkcnLe3x6yF1Dbs7D8WAikKujevg+WOZbvcHBG1fPHMYact6tnD4Pkw5Pwkpf9UFic9TjiK2kEtxhuggWYALtfnxyBJi6ebFK+qc56dZPfomfUJI8uSZjWso2DnaOgJzG1V/kzlT45UmMNM78NjKMo65YYk/SFOG3DI6xBJ2kCptw59c8GVS9nrIcAMeoxLhrT3wYFl5HQkdJfcpQevkZ5mIuKsFm+ryc8fD2xnerkbrQhJ4wensjDWjf6wC9B0EkOA56buszozLZlgEIHVmOCPf0kqCx3NtAJ49bpJhrZmwsCu3afEmWL92xbO7x4mPew3bnXaMAEtjMhrDvGWXj/AHwQfujF1uF+AARjPJzGmwFgytkjj3zD3rBQxUAgeLDI90lLWrRXrUsvkXUSYa2teFGQQV8ZJI27txHtxMiapEUoQGYjkqQB84z6TWjbAQMDOCc5jDWlWyDglj5ZkLdjJIxjzOYhrkJ4JcDnGOnuibNSqugBUHPJZD/SMXW5mdlLJgNjpmVLMD6xIJHAGeJjr7QoWxg7t04wp+6Ws7R0S7e81AyzernnEZU7RqNlhcAAADiSN5YAbfhMXfaVgxrvV2/R38Zlw9SVCxnzjqFOR/6y4a02WurBW24/Sz0kNZ6vJDDzzxFC+gEJuGTzycGVe2nGGsC+xmHIkw01rGPrMhHHA6Zhv3kHbtxzjcOYmuyqz1S6lOgBOPdIYisbmSwsPq+I6+Qlw1q3FscAY6jyi+8XcEyWJyfPIibMFeDYrEdODK1iqod46qrY656xia17wzFDnp59YBnWsYYYLdceEzG6oLsDsxbqQM5i/pVNbGtbwMAHcVOT7Iw1sNyqo705ZjjHnKG4LgDGzPumQ66is+s/rHpkHEWe0q9nG0gdccj/AJSzinaOjuyScAKR58iU7w538k48QROff2kKGV2rssrccOCMA+USna9r2hV07qD+cwH85etTvHWW2/YcIMt45yJfe4ICrz0JP9Zyau0lttsrQln59U+rgeclNY5Y4sXBB43Ay9U7OqzsQS3AHTjnMS1r7wFrxg9ccGZag9uLBYQq4JAH/OMe0KANyjJ4PPB9vlJi61Av1I7seCgcn4xivtr5OWPjice7tFUdEUd4fNCeD7cSv0qxPXRACT0JbmXqnZ1mt4DAg+fthvGQNygH5TlizWMwApKeBZuQfhGOl6Xb7VpKAYGeMnyjDs3C0KDvYNknBUdZVrwuMHGPt+6Y69TnUOjIjEHoH46Q3AHdYqLuP6UuJ2a21OEDBssTwMRdtu7lRjxiAtxG8kLnop4iHtuazd3JZ1b6qt0lkS1r7zaufWz55xKi7IwQcnyMylXZS5q1CDP1i2BFm6pmK11NYw43A5lxnWtnYYY8A+Z6SBYvXcAOPDOZlNeHOKTnbg9cQVrFHrUnryFxj5y4mtGTknJxnHSBsJfABz48YMzjUgbiKHwD7wYv6ZezlBRZsJ5JIGJcTWxmZGySVB8x1lO+t3leM44IHESCFBGAOejE5kDNzMHL4B6K2INaAbGBIsGenIxiCd4o2lw2DweDEMg7sKEbaT0DHpJqaqpwgclmPGWzA0MRx6xz/uiWFhwQw+OOkxaXtLTax7hUxJpba+RwD8Y/va7NvmDjk4BMi3wuTghy558ieJIvDA4PJ+MSpRibOR4FCwlmtqVhltqY6ZxKhjEsBkjPvwRAsyjLMSB4eJi/pmn+qSOPHbkCVPaND2FawD4EkcQav39mcFNo/Nz4iUt1j14IrJ885gms0u7CWLg8k7s8yv4w0zEsrsQDg5zApfrmz/7NuB8QflM1vaeqCEJp9oPQnmaKbxY3AsGTndjgiRZdWn1mYt7cfylRnTtTVFsGtUxwGOcST2hezYOqqUeJxiM/IistVWzAncTjAkOunuYcvk+BUCVPK6aknP8Ar4Y+QAGfdzG+sSLO9Y4/SOJm+jUr/llm9qZHES9enYtsrBHiQOR9sit+BYwO856+q3Eb9FDr6zuT5FzOWALCipmtQOoWXryN2L/XzggnpFJXSbRIV4359rEyfotRXDVrg9c5mRKb29VLHJ6ls8QXR6gk51pVgOP+jIrbXo6QcFVI9suNDpxkitcn2TMmn1S5ZtazAccKJfudWemqJyPFRM//AFrP6afo6AYWtNvjGqm0cKsydxrOP9d9/wCSEaqanHOpB/8A5Yk/+tT/AIYwsHiFBPBwTIJsHPDHygqXfnagn2BBLouMjdz7pNMZLDqjlu7QjwBJzKs2pCZ2Vg/8JmxmYHhFPvMjLOvKofZma7J1ctvp7LlbRwf0OJYnWKpJffn83ZidIu2SCFAHjK9/UvBK/OXsz1n25dh1oBwzIp8lGYoC2xCbXu3LyAOn8p2tyEZXGPOQdnXw9kdjr/bh211MPXruPGTjiLNWi+swYgYxnJP853mZSOhPsAi3LdBWQPIr1mpyZvFym03Z7J3ihMZ4LSaaez19UFFPkRidH8kfrUgjP6AGJne/TIxVNPnzwg5l1MFWn0qE7W8f046wrtHdAE+TAzLZqtEMK+nZvYFEWNZoAM9xaQ3TEg3IBXWWOQfIwF+c9Fz5tunLs7R0wcKukudW43Gzp7IgvXkimp1z494JcNdxnpqJZ2BJHSVFqk5rY4J+AnDY3Vv3itYRgbdxHJkD6WRnvNoI5z4++XDXfR2Ukt3bgHwGMQssdBuCZQeWSflOTp7dSvqd79XxHjGd5egC2WvzyMLjOfdJhro98VJ9VjnzxxKtexPFRI8+BMoY5VrD0HQmW77vvqOvtUZyPskw1qFuScO3TAHlLGzHG4g+7pMwZ0QBSuCfEHiStjquVIIHgRniF047gcsFPuOIo2esCKnPn5GUOQuQyrnxwTAWWoQHC7WzgiA0ttH1c+OM8yrthgwdwemAMwY7UGTwByQCZVO8f1ltOCeAUxAut7IM2Fzj2CVs1qV5JG4Dy65lrdm7nlvfFM9QI9Tp4hhIeVD2gW5NZA88R1Oo3IGx8PGUCpYdyoxbrncJdq9zYVevOTHg8g6qogF+PZulxbVYQUIIP5xMrtVckoo8ORJFaswVMZ8sYEnhryubkViG5PgfCSdQqjLMB5RLU1Irfk8569esitM4BpXC9OcxkXadXqAWOCCPAhcZk79zqxcjnjBmZ2qxvNjDBwABxLmmtjkWbh5E+MmEtagzg4DqV892Id6NxG8fPMyCp1G4EMPImQzbgEIHwEmL2bBb0HOcywtLJgDx8TMgd0OBVnPjj+sobrNpdULAnOBGL2b9xY9QoHkc/ZKGwq3rMsxPYtigMh3g8EMBiVF2jIObsP7wZOp2bjYCx2MCPPMqNQGP1gce2ZfpOlIFY1FfPXPjLnUaRV2rbSGPAGYxdaEs3DJIA8OeZO8dN/zmJL63swLq8dSVjVsRiStiMvQ4MYdlntVDnI+cslzOMKR8QeYsMFfcwXjo2ZFjOWBJwueOOTGGnBl5JdcjyUnEut3OCSQfZiYdzbsu4UDwAgb2I/J3gvnkssmLrd3lbYw+7y5kNZt6DJzjp4TKbcrvKgnHQZ5kLqhkNXVxnHPGJMXW5bAwww48zxJyC2Q43ezpMgsdlLNwAfOBCsDlQf5yYutTWI35w++UFrZPA68cTOqNt5wR1A8BIZmbnKjPAIOMxhrT3yketheffAWqGI9ZseBWZbHtYlRWhAHJGc/OQi3blas8ng+XyjDW1XXbkAce2WVxjG7Zz0B6zLWXFjLuIHkfH7I0Hdn1W9UcmZxrXHB720bztGMAecvsYDYAoXwmE16mlX/1pHyM7imSPd7ZfItX1NWGCrz6n3zrjnrZYAihju2jpt6/KUBFzBQxYnnrj5zCb3QAMd7D88DO2WTU1uVJpO3oXC9Zeqdml71/2D2VA9McnEsloCqpOARy1akn4kzntoUBNiUKDg8byD74otXU4AexiRyqvuA90uJrp2d5YUK24HTjP2y/etjuwSB4uWBGfKc9btLcoU3WKAcBX8ffzJJ0VJxXevrHn1zyZMNdBNXp3c0mxlevknHBknVVd4e4tRiOuQVmJTQ+WFhBHTkHI8s4jVREYPp8726q79SYyLtamuIYEsgOPFjiTXqrACfyJOeCGOCJjprS8tW9DVsp9YrYD9hEc+nqrwqV2MOmeMH7oyHk+rUrsbvHUHPg2Iz1q1VQxweQS3/KZET8oO7pO3A6kYE03132KgS5aj5CsHPtkDHtpUdMsPHdKG8AYDlWODkMD/IGZVd61YG9Ap6M1WCf6S1FSMx9QHjIc8Z9wg10FuRkG0q/mxxn3RVmtKEhUXBO3loi7SCqoMO7YE5yXHX4iL+iLequSSzHO3IIjIeWg6ywVlvUJHgmSf5Rq62t0FmxuMFsjp84tEtRtz1khRxjH9IOjMwdw3dsMYIBH2SeFOGorvOKbCHXrlOo8uTNFSOFAcjaRnjj7czFajChHZtpP6S44i/owZu+W+/avRVIO4eWIXWu5FrrJrsUE85Oc4/rB7l2K5A3HrlTj5TAxVVB7u4EcDYu0/OPruFaYNV+/wAC5Jz8IxNOrtKp+T27gc4OcH3eUsdRqn0/+Srbuu7r7MxCWXbPVKYsOFXb09nXMirT1ITS+7AOcKOpg01brFXFinC9SXyB7uOZem83uW2hlPQHGPfM1uHbGywjGRuPT4iSdC91iWna9QXgdD7usDo2X7awrpWQDzz1km3T0hM1r1Pq4z9s5xtpRctW7oTtw6qAPjLvSlDjuwA2OgI/qZMXWl2otY4oLZPVh6o+2X+jpqK2a2iptvC44mf6fZWO8NiKm7GWcZH3yra5Np3sAm4kgXAbvmOIw0wMTWaV0LlmyAVGBj3mQowBt0dYIwGDl/6cRFPaau5CsBjnDndn3ER+q7S/JhKxVnqwDA4+J4lRDU6s1kpoKmUkcBiPjjmMWm0O1l+nCsBk/pH2gzJZqrLHG+gBVG5WsOM+/bxKXa5ksVvyIfxUuWUn5wjdXqL9PlxXdtYYUkjJlrDqb3rxVqVbo20jGPsmGrtm50YPp6mVR6u1yAT7zIHava1m1F0tKrycBySfLnGYxddRtClhWw3aistw3r/9czNrey9MtZ3am07ugwCcTmV9q9ohrP8A/HMGzkOVJwfP2ytXaXa9blk0Zck8q69fccSzS59Is7I7sjZd3oADEkY/kesvZ2fcgHcuQ5I3LWGGPb4yWv7aRN+o0jNnlNgU4Pt44lD2j2nZTjUVWKc+BAM1tY6xptr7QoRU+lsg3DDWgn5HHEi1u1jUEp1emssHRGr5I9hzzChte1WwLUePzi2PjiK0/ZnaN+q7z8i7D8wHA+GeZNi5fwXb2V265XOuVdw4AyD8sSg7F9IeO97WanH6bHInaq0HalR9Zgqk5Bxnb8jHtVqbXDNrAp6YFGftJk7tTi4FPY/bFb//AK028dA2cGa10Ha/+x/Gu9Rzk1ern3ztrpb1LD6evsJqGc+fMq/Z2pssAHaZyB+qHPxk7r1rjDs3tcNu+k1Wseh2AY+yXs7P7XsrYvqFXzcKPD4ToHsvU1qUXtArzyzkE/PEVR2Zq72aq3tavaTkBB1+2O6dGBezNZZgW644KnBas9ZWvs/WV52arSFc4JNTZz5Y8Z0avRLUfScr2m3dnknPSal9HrKAMa7UuvONgUH7Y9yfae3b+HKWnXoCbraHRTySpx8sSC2tU701NCBjhCmSR7xibz6N63hm7Rt2jpyFJ94HEv8Aiy+oYewluqkNg4+Al7w6VxrNH2i62NbrBaw5LK2OPaMcSdNQ2nsDvYpJ/RfeW9nSdqjsNlsOoGqsR28D9U/Awt9GzaV39oXLg9VrH/Qj3Ie3WCt7ReAl61VqOVdcH54EbbfZbuWu5Xx1XupFvo5p2dkOv7QfHByqyD6NLXXsXtTW1BuRypx7JO/E6ciLu1HSralOpZvA90BzMdHamsasm3Q62zwBXb5+3pOxR6P6gVlD2rYye1FJPxMePRfR2HedRqzhcbTYAD8hL34k4cnLq7T3ZpbQaw5OR3hU/wBY1u0dRcitX2Zc2w4/KuBkfCbz2BQigKprIOe8WzcTKP6NaMLubWXh25YkcR24nXkxHX6huPoBYFc4ruUEfISV7W1DOA+gtr8MGxc/ymjTdjaTT1vu1Vuc5L7sHHyk2aDstMd52s7FuButXOflxL2idaVdr7xVufSPYDjaAwz8sSq9qEVA/RyrMeEOTt+zMsNJ2J3gP4wdivDf6x1+Qk26bsiy0Ye4t+aTYT09wjtPo637JXtVG9XuDkdRg8mS/aA7vD02B26DBxj3yyaDsq1n324A5P5TA/lmS2n7ESnKa3cFP1u8JMuxOtJftI9wHOntGMYNZ3Y+Ey29pMSWRdQXbHBUY+E0LR2W9Z7vUEKP0nYShp7IUCkaoYzkDeeDLLGcpdnaGqUb6qty45G3BzBdVq7lZ2AVfLgH7I0aPs/J263B8QbcA/IRiaPsxTk6ivewOT35Hyl2GVzr7tb6xatHGRyc4+czWajWMpU2ivH5oZQROvZouzrD3RsNm3p/rAz84r8X9kq2WBAHUm4S9onVg/GOpKJWcjb0JsVTIr1bB+8YMAB6xNq/dNZ03Y1gwNS/t3OMiLtr7ITKiy1jtOPy3H2ydos465HY+rrftDV1+sQzbgF8SD7/AGzuh1sBOT6o5QuAfjPIdhsg7dUPYa67CVLA46z2x0nZyEF7AxcYJDDmcvS5eHX1uOcmdE07gYRl8OLOvt6xyjRVUiu3nn9Mk/IGFvZ/ZpNdeGs8VzbjES/Z3ZjMd9vdsDyGsyDOzhjV3+gWpMU2uOoAUr/PrHIuldQ7VhPHHU/GZh2d2YUL2Wrs8AlpIjE0fY3d+rcxByNpsJxIuLbtA5Kjb16GvpNVVWhIGx0U/wDDiYh2d2OxKhLFB6+sefbA6PsXTgncF3Dncx5jVxsa3S0+q1gUDphZK26J2ABVj7VI/pMKaDslVDVlgCcgiw4/nND06A/XtAzwPypEg2LZRuwBke6QX06hizAY65E530LQLZkW58du8n+spanZ4IFl/BPqhrCD/OMXXVGy0bkKkewffLrUijC1AD3TiHT9lqocPb16iwnn5yiv2QzkN3y54ObTj+cdTY72xCMYUSDUh67W9hAnDOj7Gdztsc4H60gSyV9jis2LbkrwNjyYdo7Q44Cj5Svrd7xVXz1Of+U5NluirAYM5c9PypGJK6ihVU2jAHJLW5I+MuU7R1SzICGZV9uJUlypK3g8ddswjX6XcAL6znp62ZQ6/s1LD3lqAjr+UOPlJhrXnVHmu5GHiRWRLj6YpyLkKHzrbI+2Yhr+z9wIbf5FX4Aj/wAYaNVBLrtxnJeBaxdYxyt9QBPXumz/ADkY15+rq0XHnV1+2C9qaEjKgfAjmXGu0iLlkI56cffH/wAP/qGHaH/eq2PkKsSpGvAKlwg6blQGSna+hY9XBzjpn+Uae1NKuC7lAemVjb9Lk+2UVa0WEHVMVB+sMfyxIfTa5iCLF8iCoj37V0YBIDMPNUJlh2ppTgCwc/8AXSXb9M5PtjbTdqesqalPZkbR8sTN3Pbq3AKwKnqS2B8p027Q0joHGqKjrnbmQO0NP1Ba4/7sbfoyOe2l7Wtcq1uxfEo3UyRoe11G3vBYB/4mMzoHX6dVG5LEB9sle1NMWKJcu4DOCM/yjb9GT7cm7QdsNlVYDHgXBEoul7Y4RqcD9PIM7S66rJJaslv0cnMXf2ilTgLQrs3HXmXtfo68XHp7P7T5F2nyf0geshtB2gNx+itjww54+GZ2B22qnB013AzlVGP5y9fbNNqFkqux7VA/rHbl9HXj9uWNPr0U/wCrKykcAqeBLro9bZVzpkYE/m5UzbZ27TX+Yd3kx+7MbX2mzVh+4LZ5O1v+UduX0deP2550mr7xcaIipBhT1J98oPpCDe2kGWPAKYnU/GboufozhvBTMWp7W1Z9dayi+Pq5P84ltS8eP2zHW3m1SKBWOjA1HrGvrxnBpbPiWQzN+Mu1bH2I5CkfW2Dj5yx1faLA0i7cw4IwJpnws2pJbihsfpKvX4yV1QTJ71wd3IKn/lMl1LWsxJbkDKjiXFNIUIz+t4Ak9ZUaG7QUVnN1eTxg+HzlKu1K669tti5548pnZKKg2/TptB6sxJjf9UK521gnwKcfykU49pVtt2Xbt3iplL2L7e7ud7AemREHR0KSK9KbAwJ4UD4GNqoDJu7nuyo4y/T5QNiWl12OcqByQAfnxL/TFCgDJ8gBxMi7EqDfWA4JBOT7oprUCqA1wAILBeTj34kVosvO9RuUFj0OeYwMrbwq2Ng49Y8ZiQVJA32KhbIznJliErrYgsQOp3AHMENXIAresIPHjr8Y1qlZAtdr1nwKtxM6MHCu5uAHgWBBkuyNg9xYQf0SMSKY4Ccm212HQZzmJPel+871l2/mg4xJHfKv5Olq+PzsD+cpVZdu3Wqgz4Mw/pAcNQXwpc58xLC+u0mtiwOfOJZK2TcUQEc5CmZfp1ZsIsdGA/MWskxg22amlvU2bnB5y2ZBFbJuanOehxjEQdQo24qK+Pq0nj4mNW31cMSoPOPEwpbUO7Y3WIfDYw+6SmiQWZXUMrYx6zSHtZ8vVaA3TBrBJ+GZbcBSrG1CR/4eMmDDe5apGKahiB0G8YMy91Y1uTqQr4ztB3Rwu+qHrHPiqZGY5bke0Gqpyw6+pjj5yaYzDTWMSov2keISB7Lo2BN+HPPrCN1dms9bGmRV6rkkn7JnT6U2GsQDAxjaePnLtMgo0aKxy1JC+YMYmiqa3gVIfaeT84svsI7zT9TwwbmNroosDWMGRv0MZ+Mlq4udPWgbC7yOnrZi1qRxnZYCT9UDAEYtNQQjdZgHJIUR6Vh+VbaOhyJNXGYaAAh0/JkHncM5+2MShEZnDnceRzxGnTIcBmzke/7Iq81ptBcDB88SauL93YwB77g9RsEq1DY2NaMdQT190o2uoqYh3I44AbdmZh2hSzWLsIZemSQZPKtQouZjtssVPeOfdINLqT1YHoT0gNVWU9ZnQY65ODITe9ZG4uPA7jjEGBatQlmGTcnmWEstbk5ZiSeCFtA490i3TrgC5ByMjDECV7rT8AowZOfq/wBZDD3Q5GytwF4xzz7ZIq4AFJ2g+f3xC6yipzsa0g8bdp4+OY4a3JyjZHzk8teEWqzZXa68+BxxBaGr2nI58dzZMeutrsQsVY4/RBimssuYioHA/SJk1UsWQjGHx1ByDLBvVLYbr4NKMLbBtKMvHOfGQ6YHGFJ68wOEl2orBWvTYKnnc46+2LJ1m0F7KKtx6ueM++aUu3oEWhlXPrEpj+chkVHV2JNan6iA8fDE6ME3X6qzTMveaVsjhkckznunbN9fFliqfBAcGdruqLCLKa9rp5+XymmwEVjPCt4hjj7I1XBq0XaDKe+1doJXBAQvn2SBp7VOA7WOpwFZShHxncA1Q3NW6sPDLHiCrqbVYI9KseNysc/GOyZrlDSa2t1a/Sq3vfORG2UOLgyIKV6cHIHxxNwe7T1ks9ZAPLFTk+4QTUo7m4Dg+akfZHYsIuqWqoFWs3dDYenyGJbT99p0AZqbUJ6nK/1myq2u9iS9jA+HgPeMS1NlLAilUJXw6H5yaYWoW5DhQLMYOx24+cCrMmWrDogwqhsk/LGJoYMa8ixcMPW55HxBiAwpbCa0YbqSDJq4vX9HbTIVrAbPQgriKGqK2LW1FpXnpYcj2cyUs5DO9Zz9Uquce4TTWHNRVUrYN6xYjPPugLArutK/RF3BeN7En44hVXU/6ysrwQtmPsMqyWvd3ZexcDLDG1cRFujTIFOrFJzjOwGBrTWUIxSs7lPO4gnB8jNFWoqeosal2gcqMc/GYH09yVmqm3cWH1sAj7TL06PVVWBLNfWy9WHdqCPvjweVrdZThRZXsBOBtt25H9Yl9X9Fs2VqvdZ/zHyQPcIaiurum3WNaqHLbMHP2cTPXcGYNTXZZu4JcK2BLErTfqK2Iat6CpGdu1iT8jxLV1GtS+O7woOGvwPs5lrCyFarK2VD+cgHr/A8CWU/k2UVhWA4DJnePOALqbLag5rqevoNtjN90ixNNUu69rGcnOFt27fYMQprZxurtauoj81AAvwirtNqNUu1LXAY7d4sU8e6BdbKsWsV2KF4drNzCWW0GlMV3eOGrc4z85ir7L7U05YV68uc+sCFyZup0uorrLW4IPH+1x8eDiPC4rTYLKnrt9SwDIsGDn2YMEDVqRZc9wLbimVXHu2xt9HfKu1bls6jDDr7+ZWrQEby9Tu56kXCTTEbGupB0ylQhOO8y38/GQXv09bFtOr4GeSAZc02UILdl1rq/A3ZMLBqnrtJRFdmypCHp8v6S6YSnalmALey9qn6pVFIHwjbdZdvFZ0FVm7ncawcD246ynfamhBdayA8KFCE5+UuuruZsV1rtB8Bj7TAunaJ2mxtPWFrGNq1bffz1Mf9OTbWwq0+5sELaNi493X5xa6Dvbg5tKkHGBZkEe7MfdX2Wlw7yhEZBncVP9QZnYslVHbWtd7B9CpZAfVKoDkewHrJv7Q1mmQd9TXhj6uxV5H3x9Wtof8A7L3yAckYwB8o+rTdl3HvLeyl356MzH+Rktk/DUl+3PbtDU1kvVTWARu2sp/n0jKO3+0ms57NVvIKM5+OJ0Hq7OqAFXZVOfMISBM/4w043LV2Yu4dcVkAydpfwZZ+VD2pr3dVs7LaoHl8jHuwYw3akgj6IWfqoSwkge3PEfXrLbHyFFXThWOPliPK3CxDvpKkcq27+fEmtZXMs1+rRQD2fqN54H5RcH5yX1OuCqbaE3eOHyfd1nW/GBU4P0UBPzWyMfZM9uuoZ8tptGzHptscn7RJ2/o6/wBuce0r7GArRV6k7kJPwxMOp1WvIY0pYGPB26c8/M8TqfjIpbirQKzdPVsI/pL3do65SCezVOfHvN01v9M449B7ZeknT1bsDlbAQT7frS1HaXbtD939AqvKDLbxz88mbm7V7XDHGgr2kcYuYGYEOu75n+iIWfql1mR9sb/Rn9u1ptV2nraSdTpatMPAV37ce/IOYNorCCH7UfI6hLguPsmRdX25p6g40WgAxjJUdP3pit7Q7WtfP0PszefEV4J+2ZadRey6rmZ7dZ3o8MWE4mmnsytDvrasHpndyZyF7V7dAFX0Ps1F/wDgj75Y67tZGUWpoQD0xRx9hjyvh1U0TrbkspXzDnj5SyUW8f60hQZyuSD9pnHt7R7XANYTSqCMbgD/ACzK/Tu0dOGIOkLeOxeSfiDJlNjrihVzusBJ55fwljVgBa9hz4GzOZzPxv25agammnC+BrBz9gk/4g7UrOzuR3nHWkFDn2gcR1psdasFF7tQqY8S68SDSUO42hvMl+D8plTtW81KdScWbui1oFx7MrmS3bWqZylVnAAOG2Dj92MpsOZ72UDZQ4GejkED5x2mBQs2KkA/8TkznW67WNZwGII/RQn+UbTq9eisDTYNvhYiY+wS5U2Oj9MNdh3J6vg3UfZLWW5XeLmrI8DWTOOnaes1F5qfSUb15zt6fKIt7T7WV2ZNK2AOe7bHHng5EvWnaOq7WbwzWBvIGo/0gKgyM3cPYGP1TU3E89/iDtq/vBRVqPVGcep/QZi7fSXtvCoq6xS31sUkbfiZrryZ2PUoqph7NKF8RtqYyz6XSXqLF0iG3qN9ZH9J5Ne2O3EcqW1zIMDJIBz5dOZS/t3tW5WV01aFTycKwl61O0ep+hkEk6Khc/orn+kztp2Dh10aZ5yNuf8A0nnq+0e08itrGQE4BdAMe2aLtbrVsCNfa3H1q8bT9kuWM7G4dlJe7j6KtRbqSn8uYs9kV1eq16OB1HdLz8pzn7ZYuqLYfaFPI+yOHajuF7rU2WNjgIM/OazkzvFqs0lCsrJqQgBy64GD8DIeigoQri7JyMhRj4zlXXd+jWFrN2ec1kfOY++qr5UMGJzjYcH5zUlZtn07tWgrqy2EORzudSBA6SmwFarUcZyPXU49nIxOJ3pYMt4NRGcbgHyPgIPohvXcHcHG7bWVxLImuk/ZlddRV3tr3NnKOi/aBKNR2c9Wxr7Per5P8szJedPpaQ603uOmQ/MRpNfazOyVNx9T8oftlxPw6+nTsqtFQAsR1ewZJhqtN2ca2Vg43nrnB58pxbddaNveKzMT13MMez2zTU9R9d7LWuPrBQTx7j5fGMJXOo9H6KNezNaRWpyuW+wzq2fRlUJ3te3wCg5H2xY1XrEjSVrxnNjZ58+sEey9Aou01bqfzVJyJJxk+F5cry+VfxlQyGutyxGAPUxj4xj6tRWqlFGPzXXkxbXGnFWysFiMP3JJHzPMvfZbbfXWMuVGO87rCmaYxOn7SrAKldoY+rlePd0k/TmQrbXXbeD6oxgQfSv6u9FsT/w85HuBgH9Ut3ITAwARt/rHgVbV2X7hYr0LnOQcke/AlnsDU5S/dk4BwD9kbSLmUsMJW3A3kN/I5irtOqE21ljgEd2idPbgwEomqrsZlv3L4hVAk3XMUBsUA54AYc/ZxJooevYLfpBB/MC8H2kGdBWrcd0NPZsHJwmPnKjAmsIRENZZmOB09X25Ealjq35O2vOeVNWRn35lygW1bBS+CTtxlSB8OPnNVpsUowpBrI4H/ORWNNZl99qrkfmis9PhEvfY437mUZwqlF6e/EfqHDbdlS15JVl38E/1koNmj2X6StX5AKc4+cDLZc+nratrEddvGVAP8ov6QrKiVapO8bHKBcD44myuhVbvWq1AbGOo2kSPoKVb3XTWajf4AKCB78S6OfejkBX7T3FvzWH8jFLp9QCzd5p2QDhSgc/OddKm0+O+o9UnIONxUQuoruqZhpiq54zj5wuuQLNTUjc0NWRzuqUfIDmZibLRjTVhmb625MAe7Jnbo7JtFYtVwVXPq4U/bGLpF79W7tRu4O4F8/DwjwSuXVq3oGy7s+slRgtgD+Uz26vT2NzTphz1dD9/M9G/ZaKocVLvHODjJ9uIptFeDhaaH8WVqxkfGTTcuuNVrKUc57P07Y6FUx/UzXZrS9RAqetMYyAD/Saq9OLWKrp9MGQ5xgEn5S12k1q3D1UQY52NjHzEsxm+WHSPtJsS/cpA3DM1NZY5KI4AHPKj+ojW7PbVYrVnrx09fOTLtpbqTtsVbF6ZCgAfAnrGmfSqd6FIOsqCY6KBn54kBGI3JqnVh4GtDn2y9+l7vTfkdO6nqWGCZmp7NoIazZdyed2Mn3QE2pdVaXFiIXGMu2AflKq+uVdtGpoODjOc/bOlZVSFCisVE8A93uPx8JYVMqgMpxzk115+yNHLss1dFYBt07HH1iCSfYZavtN6GLONGfAKBjPxnSCJcoXYrbPDZgfGLPZ9e7c1VNg/3BtxGxYxfjKwKTZUlaDwRjj7IDtmngJbXkDoXIIm+jQVFWCIVbqBg4+OZQdnWs7Nt01qk/Uavp8ZPBP7c4azXakEUW6Kmv8ASZ9zH5y66jU1oynWpdt8fVBz75vs0Wm74I2lpQEdawDK19k1HeFpXPgSoiYt8/DnHV3LWu/TVWOvQs/h85VO3LqqiTSqsx4KPkD4TqHsuhSttgZSOCU8fsgaaGfIXcp5G9B9nGZdhGfTekdjU4s1SBx0D1YzKXdtahsKmtpJboRV0mvUaGk0grp0tY8bSOfmYptFoxWFfTimweDAcyeBir1mrs5fVWWFvzUrzx84DtGqtdrC3P6QGCPnmdBNFUDtayuoDkbFA4lvomnRQE1dfPmM/wBZdieWBO3KguN1m7HBY/8AKPHbNGAe+GM8g17j85tbRJlQxrOeRg9R7pB7O0jKyimrcCegxJsFKe09PcoCNTznAZSP5xz32IBs09R8ThQc+fjxMo7M0gOe6oBzzmVs7JpdcK/vNYz/ADkVa3X6vGUoVQeAwwZjXVa5TtFyLv54Zcj4x69i1uCotbA8WUD+kzP2G9rquV48cTWxMbBrL0r9fUUOx8cr/KWo1Flm1m1XB/RUEH5TC/o5v4aw5XoAoGYlfR1gxcau5CDj1Fx/WRqSfbvWagdFVWJ8zjA98SzawIDpaNMyt1yWnMbsjWU81dpagnyC8y9dfaVYAXXNcQPq2VgzK5PtpcduIxdmpRWHCjOBFt+O/VdtaijHGypSfti3btUWd2mo3NgHBqBELE7cwQwUHzSoASn/ABoqHaJVrLNSL2XwZAQPlC3UdoLUbF1FFbHw7jBPumIr23WhKBWH+8cf1irLe3UYfkKgx6AvkfziklronWdoMoB1CknnioYEsmu1RcH8jYW4OUK4nOq1Ha1Yax9JVkn1n38S79oEjc+irJJ9Y78k/ZBldVjc6qp1CZbpt6D2dJTu9UVKADCeJJz/ACE5y9s1DKDRmsjoS/8Ayk2duI4wdM3t2k5jyY3nSa5WW2uqliTyV4OPjC3T60s22o5brg4+ycsdvHT5xQ9aN+aGLH7ek2U9vi47kR8g8qw6D4SeVzwd/r9bgg4YHowzj4iPfW6wA7WKAjxTP85U6uuxMWbh4ngjEj6XQQih3AHTC8n5SAHaF7rtvKlh0wMZlt2rGGKl8ngiZzZpxaWd9TZjgAEkSLLasA2Neq44C9PjkRhrV6uVawajOMEgg/ZLLW7gmjWvWfJ6QZmTUAY2EkA/V6cRwupdS+1w7cYDcSWLD1rvZlFlyPn87u9ufeIuzTOr90LkVW8QCOYlQC2bFVkzwcc/zl7VCKDTZt8SpOBIq+n0qNney2HzORJbTaQ4W5RuHRmOfhEUPbvxZqlbxAbAWX70NZgXVoT+gv8A6yBT9m1nlbSOc4H/AKxv0StGCC1tp5YcHPzjMKG5tRscYK8/ZGBkyoDV7emR98KVtRU206diAeMkY/nLsbkBC092eOlkmyykDapPqnjxzF2IlibmsOOuAePkRIunC/W7cstWBwQ4zj7Is63V4C1omW6bFI/nKrqaWyDZn/if+XSaKrkNe+sg44BBIz/SRdKU3isd8xyeSuACJA1L13Gq2hyp6NsAHzBl7qg+Wbk8DOefsirNXokXaWDEdec/14gPN9igkK2zH1QuQfjM/wBK1bMO5rRfMsGzNFKUIjbdrB/qgtmLrAIPPRsc+H/KFFOosYhHUqM+uSvB+2XLUY3LUSwOMgHJjSVrXJ7thngHiHe6UOHuKBiPUIOcTKvP12U6hm2qrN1O8cgxy93SpIrprz5E5Mr3G1/rEMV5wgyfiZnt0veWKLVNwbzOCJ0YaKLLiGYKhz0Xw+MnYEBsrWtSOqZ/nn+kKqq6iEp2YxwAhOD5mWP0iq3cWSxCMBQo3D44gMDhWDlAXYfVQZEii4PqFsuRVxnnk/ZFamy6go506qreGRj5S1Oo0931eufWULwPdIp6XVM24kmtWJ5Uce4RjXKVNi17vHGf6GY2bRLcvenLE5yVz9sfp/o9vIK7VOMt/wBcwLE2X1B9Su1OegH9JeiqmtiCAjH85SefZiJs7RopL1WMruegqrIMNNq1dHADru67iRge8/0gOsHrGyivccc46H4SCgt2mulBnqX8POVprrW3CsbDjlq3JOPfGmhlrI0+AQSQWyd3v84A62WWqKHRFJ2lecj3YMrfp9pLVs5O7DHJOD7iYltOLLC9g2svBXJCn+sbVSlWMLk1jolh9X3wIFGqp1W86hWQdUZOGk9/i5x6zKx47wEY90bbv1SbqQEI8WUdYBbAi1nYWYYZmXr7eOkCO7BLba7i+3hlUjH3xVumsKCu02sB1div8sZkWJuJdhYdgyB3hAPwE1Vami6oIa23eK5JJhGOjSumVrtDlm9VQ2cfKaaKEuQJYoLHpsYqAfeZmKr3hOlqtrsPVe8PPwjA91Y9citz4GzkfbFEv2Ua8vWzDP5pbIz8oylOAmqu5Y+qSx/piT9Jf1EUO2R6xDRt4qNOxbru8UF9pbMmrhGp09HeKlNouUHLI1p5933Qudm21U1/Ryo6byBj4R9dOlTbdbXWHK8ZAB+MK9QSllNFKgLyQaxkfDxl0xFGjtc7w9qY6KLTg/bLGm6u9SLrVYn1l7wHg+wiQLXGwWWisMfWU1qFAjEda77NtlbqfIkGZUq1LSxFGovJPBwM4+yJ1KXu/wDqtrd4oG/aAgJE1s9NKDOoSvcSxOdpPs9sjTajRo7d1YWyTyXziWUxm015vzXqtUxbbjDMDg+fSak026jAV7SOFPC8e7yin1VWWSy4dcDgZz/ORYl9tJJfcCeMOwKwLHRpSNtu3YQcq1mcmGn09CLhkosU4wqowPPhnPMfSLaa69xALdFYlv6w1FrC9O7ZMH84NtXPyMmmMtug1FqCqiqylD0C7VIHl5mDaMp6gsvTP6a55982gX22lSLCowTuyevXBGMTclmm3GkuwNfPrA5Gff1jtizi5mm0HeKK7LrqgOMbPrGam0QqpCprBhTx3h2n29MRgZKFRjY96g8ZVlJB90aluKmsdKlbrh2J/nM2rIzqiWvX+WpIXwqtIGB4S1mnPe7xcVTPHGR8fGOrrRlLdyin/dAGfdxJtKBGazTn1OOCcH5RphFGnJdnZy+TlRuIGPYJsehwD6ruDj1S5z8xMwtDpWEPdA8EBiR8eJH+qNaEe1yy8HDMufhAs76k1cVqPABvVJ9kWtfaDMhWjuxnxtB4+IlrNJoWvUh2cqclSxAx75v7jTvXhUbnkhWbmTcXNZFOursashMgZGW592AI2u12Vi9arYMA4HJ+Ev3K94W7thxjLMekX3dD37mocvj1WYl+PZGriyuSodtM4JH52OR7vOVvSjHeAWFxgnD7dv24lmZVBYg6fwbIHPl4RWorN59awKccHu8g+Q9skKEqr1tm4GwFWz6x6/LgiLXRXV6stXWuPFmbp7MeEyHsu7v1I12o5HrFdw/qZtbszvqh3mo1JRFwSTn4zXwyuqFFNjUUuwOCM9PjFHU6d3Nd50yCvk7bOYyqvuKQGsZkA6soyR74o6XfngllPqllH8/H4x4XybpNRTfWF21tu6EDJMWfodbOiFQ7nO1mHPPPE1ugqoAUEKByErGc++FZqBVgiu2ON23MmxcLsIZchipP1ShxK11izqrMSPzG5GPbmFvrOzWBqyOqq6gyd5VTb3ysmOlli5x8Okg0k3bFXLYPBIUAr8YuvS4UB2t3L0ZH8JYKvcubtRW5cZUK2APZxMWlem2t6Wv7tR9Vu9Iwf6xFblHdpttsL7uqlF/njrLanvbHRKnuVF8SV9b38czGveMvqqpAJC2d4c/847SiuraoLWWZy5DniQaFNyFCpyMZbc2GHux0jWcNklRuPGWAJH2ZiQyi5u+rILdGLDEioA7u9dQoYkbSD85NXFw4Rg2fWB46c/CS2oZ8L3brk57xTg/bmZjp7d5KgLS3jvyf+Upcllas5RiTydhzny4mvlk9bHRRjec5zv2n+kzuEa3cysD0xleD7ZNW9kCvvBYZwfCQ1dgG6xW455HJmp4ZpVlensLO9SuUGFbPIi8UioJsOFPXccn4xlqsxXYhbdyBuwB8pZawikMjE7eXxkzUrOMP0Wpbi6UkowPG0A/OZl0QHqursN2QrWgY92J0e83oyLUxXoWUgH3zK5Koy7WezPHeYJAm5axZGe/TYrHdowTPOGzx4TENOdOC6tWpHh3gb485xNtld+pXu3ToMjbwc/AyF7Nr0yYuCsm3guzZ/nNaxjHbSwVPpH5awHOVAGPj0lbmuttUCkFepVhyfiJq07aQo/dubAeqAnj5mXSuitO8xYAx8TnHHsl1MLOnqtUI3djHRcng++Z9TfoOz1VbAneWEKPP4AdJv+iVvUli1ko3JsV/+cRd2do7HFiaYagg43YXrG/SyT8ladKgjCypKzZypYbjn4x+opwK6wawOoDDbLdzWo2NUUI59YgYHsl2KNgIA5PQM+7+cus4yXaKwOGJArUk8+HtEXodWnaVbNVnaCU3BCcEeZm+0kYr7xFyOpEU1KrwrqPMBtvhG1chaafewDMGIJ55z9vSTVao3UOFV2HU55is7WFYVBs5yWOfs6x1i27dxQOx6bRgiELevTJtTvErTx5xk+/j+csaFwPXazJ6qBz8ZAsd8o9SDZ13EiSNQte242V4HAQH/rMHhLaelWISu0k/ovjPwzIVSrjFrAMSAC5jH1NBrVmLnPON3HzEsO4vCB02gdGNmP6xpgQvtyVXdnO/z9kv3is+S6hvHCnAidbXUyqS7hRnhXHPvyZFFdLVbKm7pjztLZB+2FM7xu+2nHrcAKh+3ylXtNd+5Nm0YG0Vktn5yWR0LGy3aABncpI/nFq9XCUqNp6u7g/acwip1QVgAXdg2cOAAPccSM232ZNjIvX6vJjqaqWydqvt53Ywvv4l1PfWFgwUKOFBBBjTFFFuC5sVqfHdjkfKVUlXK0kLQOcgjOYw31ohVMVv/P4Smcqht1hViOQoUZHyjTEX2vePVrXaTjJfkfKOrQKmGUbsYww4PxxmIqupVsJqO9DHGGUAfPGY82uWADCrHC85/pBiFDb1BVFK8ZPI+ci/TK1mbUGeuVLAfZF9/c5aq1UrAGCzMc+8ERC93RYpbVsTnnNrMD8CYTG8qncjG0t0BDNn5mKVTTbtttc56N3xMrZV37FkVASPruAcD+kV3dXrd9fuK8kYBGPZgCCmJ3S3EEWPZ0ON8amn7tgymxR/vu0WjDUI5Q/klxggiS3aC1VjaBnODg5+ZgTrND9IrDUnB81zgfKTptENPUNz2bhyxawgE+eMyW1JZRZ31QRhypAHy5izY2wNWquDxkrkD45hWr1Vcta4ww4O48wsK1sGL1lgeFYhR/KZgiacBjbW2fAgcQbu2tU26WrOMBsD5kQNFxNnds1LMc9DjA92ZKU2K29bWVCP9njIWJu7pWHfjvayMBVXIzChqwuKS+335x84GxUpJJO0k8lsYzFfR6mLA3WZY/mGLXUbazht5B53cHEVVrBYStRqWwdeOD8pMq7Gq3RMwRatQ1SqeTnJMhNNbXbv+l2uB1UKuCIm6yvK7rG3HnC4OfdI0+sDOyCzIK5wW5HwMeTw03BRaK0VMkZOPzflLpp8KCw3HHI4GZjtLrVlKV9bjOQCJFLaupQpWptw4JY5g/LUbUX1WArC/m5BJiqw72jbUpTnLg8zIVtocO1QLN1KAn5zSCLFwEXcf93x+cC1yJu9VymTg556fyizYmcGx7B02uPGVtruTOe7J8VCnJ+6SGRUGxe6s9rSojfanNqgqed3AI+QmZV099rZrdSeNxz/AFmtRqNyt3ZbA59bG6Kdari29rdLYOc12YH3Rpip0uCLD3rEeW0DEN7d8ylGA8Cw/wCcX9KSrk6l7Bnoynn4xleqotYth0zycf8AKNMVakWruc3eqfzDgGWRVoAIFwJ4O4nJ+2WN1JbaGHHOWz/LEguiEFFtwemwkA/DpGmKtqlsDd0xc9DltoEQtLVkOr2Hd9ZSdwHum3IuR62Rq8dcgczNYNhVFGeMA7v6dI0xYtfUcCsZzwQv/OZ7NZrDYtaUkgnJbOJuUYA33N058JR2qrJ22M2eoPMaYzvqmwVNLF18lzmR3uptUFSQwGducY+HMdS9b7ipU2KenBz84bdTZlkrWoeI3dflGhdGpsztsqJ3Dlx0+zEi0ijgXFiTkKqscH288y6aMrxXX+U8TuOB84lNFZVc/e3OSeu4EiA4WWhdzYUsc5Wsj4YlzZRqKyXq9bJ8CBLV78bGBz0BAUYlAiU2Ed4O88yv/OTVxH0ZNqqQMkZXw+yAR1rIrd2ycYYjgym7urg1tQsB5JHOfhNnf5RRXSqKfBwBFqyELTY6KbVrA/RIxj4yLax1OwKegYZUH+ci29VL7bC7DGVCdflJp1B1eNiVMQcEBiCJNUptDQVaxkJAHG1sAyn0UgFV0+4NjO0jn7p0Dp3sABsrXZ44DfOT9HvZg9WqQr14QDn4R2OpC6asjJrAUDG1WbI+2KNOhByQyWE+LkTcarE9azCnPj0iDd3tiix9u380JkGTVxmv09IUPXRYcnqhIPzzM79mV2kPbpbHbxL3MfsnVcWJghCiEdNuREMzqxO20gDpsGB840xg+hU1gqml3Bxyhs9YfOQOzbNOd1enHdkdGwSZupu71QK1rfB+ttBwflJv1fd2YCev04BAPwl2mOfV2XcLQ5ZkUcrlc4jE0RqD51NrK/jkCbEvtaooKxg885GPmIq7WJURTYjHHO4VEgfZG0yMb9nVlAO8Of8AhBaJXs62t2CW6ikHH1U6ztV63SlFKqS3TGD/ACj0vCqcWEeQIx/6ydqSOXTpGpxm6zcOmVxug2n1TF+71AqOepr5+0TbY9+7cbayMch0OR7uZByn5YpY2BwMEKftMmrjF/rzU7TrVB/SCYMXSNY9hU3qAoyWCGa37RsVVdkCpnpXkxlVure4NY9Ko3RQv8+Y0xzbddfXZy9dwbgF0x9sp37VJudq0c+AJI+WZ3zSLGPqVNx+aD1ibtMrUkAGpvBlAz7sx2h1rlfSr1dUrtDZ/Rbj7YXaqxLcq9rjHKq6j+k306N6xi2wjLdfV/8AWReqKQ1jDA5Vx1jYZWZNcK6w7ae1HP8A42Ywa83Unu0ZB/usDmXTTUrUbSLnJ8NobPzglWmKg57th0HdrzJsXyvptVRYNlm9iOMOVGD8I067T02YazORxgA/bMTivT3q15GM8EKDNdWmptPFlARuSvd4MlxqaxV6e5XNqNgDqq5Ib2HMaEawfVryCd28ZwPZMjMllmKqbFQjJOc4+ceLqVoUWPuHgxt5B+ECVqrrO2sLgcgCWVmawiyuo/ohcY+MNMb2bCIhTr0y3zMeUct66WpngqOA3wEaYSKre8Nj1VKOg35OJYuEr9eqnHT1RjnzEi2+rSgsA/HqgZJijq7DcDYK8FeCT0B+MB15Ftda1AOq8kqcH3SS1lqMoAqIA4FYHy4mJLNFqdoSylWJ5RlwWm0VaKzhaqG2+C+EC1VF/fbrCjsRkblAIHwEBY1DOtjU7SehUZz5dJYNpkUolRUddqqefdC167qhmvcBwRt5Mgz/AEttwKgVIG5Kn/oTSmo3VDbqd46kbQIugU7BWrqqDPC+cVZ3u8qdYtNK894AQWz5ZlQ/ToKGZ1epcnJYNuJj1tB+pYr8YIRekRp10/cgVPW2RjvBt9aTxp7F3agr48eEirLZX3uSo655Tofef6Rzu6Kvdn1s/VWziZ7+9LFhecH1vXs2/LErWq9yzZSxjywrYlvnmUW1K6y5yPyCoAMEoSYquu8WGt7gAPqslROfZx0mjHcVerTauec7ixPzlAXdPyoZ7ByF6ZjUxoqW0MFr5z0NzHd8fZHlEVlTKc+I9Yj3EzJ31jIo02i9fGNztncfbE0a7VBu7euukPkDOBz7syeV1tuZ66soe9KHBYgBjn24lADbcltmlLsowB4Y+GBLNeK7V/KI5A43DIB+Ep3tCoUNdTqT6zVEDHvJkUaioahGaulFbPNbICTK0tbp/XFS1uRgHbjj4CMrr0lVItQ5rBwNwBP/AClLqadVYbFydw6q+0/0l1MVr09jWNe1irtHjWTn4npHacavuya7V9Y5xgkfE5ixpnNZIutFjAAMbGfB+cit7dOe8NwAC4I3c5HsgaFbYD39atg8kJmQjMQLGTCMcY28ke6IOrAUMLmat+MseSfZ5TLfVqNVhq1PeDhQztk/LiJB0ESv6QRpq9rbRuYYyfnNKPqNSroa3QLyDwdx9/hOR2fTq1uYak6h36bRaAPjNd1DsndhbFXH59oBJ+cUhoe4XvXbrLmCLlgKxwDDRajTWXgGm2ojocMFOPKIFe2oAVWozcElgR/PiaatFW9QZtyqvOe8yD84uL5a7NSiO9g+kgkkbgSR7usvb2odKnSx1PTCZz5RJ09PditfWQHdtDEqfh0lM0UMQVqHOEyeB7Oszka2tFPaTWDlXD+IdOn2fbNIuTu9thRc9DjGfsiEtZ6ns9bAOBscYz8ZOjquas26tQDngMuSvxmasXuFL27LC1RxkWd4Oftll1SacALqKmQdRZZk590xO3dXM1aCxiMFgu0Y9pxzGmpMo7rTYc8ME3uB5S4i9mrIc2PcmzPBBxkS9WqS5WRAltgXI9fJxF6jS0MFWwd4AdyqihefbiPRWqQqyoUx1YYHu5k8GVCNTfcaq0pVkHIyCQPhJXULQx7+5wqsQGt4lK9PnLCrTVnb6rJxx/OMZdRWh3NW5xlVwQDCqntGh2Aq1CsX4YAjJ9vEsNWmFVbXI8OfGY31tyVMX01e4HgoOT9k06ey+5uLSiDksa9pPsEYataQrDvb9QX/AOLA+QirS7rvW1lqHB6nPwMtqdWn0ldKljBiu5QaSc/GTc2ndkTUFCpPA25J9wMDO3aFemRF1GqCYblt5G7/AK8RHN2otyE0hWryOWBUEe+IdamZ0SpKsfV36bnHmeJWjRVIlju64PXdWFA+E14Z8tQ1Tg7akRlHDKG3sPkYxDXbaVsvrXj6veHK/DM5a6M0IVropyxyWrqHrD3Zlq1ZbNmEAbgsVKMYyG38uxvQ5qOrVgVx6pIYfGLeutVNi2D1fBuAPbM60KikVcnd0B3Z9/WGo0b3mvF9feqcbbMttmcjetSWk1Ddq1PHOeZCWVith3i5PAYAZlB2fpqlSzdWr5ySVzz8RJsNZTbbhwrewZ8pMhtUrqRF3bqt45ViNxPzi7zbbaCzKyg7gBXz7o6lTVlACw64VuJJvXuyWrAbOMlyP6RhrMtJ2KvdBUwSLOhz/wBe2POmQoNmpXkAcHk+8dBCvUKa96HY+7lA0vpnpoJAKsc9HO5l9mD4QKVUXU5FoDqD6mc/z8IxUrYtZu4b9IAkGIKW27lF4Yl/9mrAbR7BiWbSXbggdQg6sRlv5QGWKoqw+oFbucfVAMkVVvWH3FV8/A/AxN2nYWbu/AAAO4NjHxln0xVCq3PgYIXf1lRYs9Zxk92fz92cfOJcXig3FiV5wx2rx78xbm3egWvep+sDb9X58SyUtSNuEsY/V7ts59+ZUVW64kd2xAI9U8MJci0sC9rKV6MOAfZJxYVJVLaiOCTjBkrRZ3Z/KKWY/nnAEupihRrmKm4KOvgRMloW0jSNcgGcDNY5M3s23ehQErxgoOfbE95awVVWoBWyQyTUrNkYzoXoZQLlG3gV1qFI+MCNWzb2O9FOVTjr78Rt5ZaGfBBznO77pFWou7vu7KBx0O7dn4ma1mzGZ6XvuSxV7skctgfzxLdzYXCuEcYIZ88gfCaXsDLlqxWzLnA6fbEszGsDvbKc+GQZZWbCPoqVlkqTAAwQwLfHkxFK62qt0VWIzx3aADHtm1dQBgWopY8Ak7t0y6rs+jvO9asg85COVH85dMCs4xZaqbOrbhzjyzmXs1GmsVRXqDUvX/affE6eh62Na71U+DWEkyW0m4EgOSB452/MSsrBnrORqrblPCkKD88SxfdSy27g3iCf6StFa1spW1Ux4BSZa1Xu4p1DDxJRwMSiUNIAFTADxfIGfsi1sqdyrWGzB9b1R0+UvSuVb6Q6DHQGz/oRYdLmZyq2H2DgwiHKVuSinLfnBTk/HEurilfyzBlPPTlc+7rBq7Q5PcrUAOBjcDFbLGsLI1oLDnu0IHzJlDntqNeBcj/ojcMiVq1C1sARY4P5zMSB7pKaOrqNGXYnO6wAnPvhtsqDFAy5Hq+rnbIHOtZsyUCjHlkHy4mYV27mNmqq2nkAUj+oja7tVXUWZFz4EkjPwEXX9JXLImm9blq8EmBW3SNzYbfUUY3Mi9PdK16Wgt/7RUePWVFAzNVYvas7kVOTlV8ZiupsS8PVp8g9Qx4+GRKLnS0VncFznzToJrrPcVHYpxnjjGJl0+irILK6gk8pyczSz6khSK1Kr6oC+AkWIapwzMLSxPPrNwPnEtTS45YDPUqM5jqzcVY7Sq44DL0iLTYvr2GxDnhVwVPxxESrjdTVs2K+OmcD+cs+8d3Yc7V8F8D5eUob2upZERN64JyR6w9szV9+rB66a2I8FfIX4ZlRpK0agEHvS3jxnHyiLqsWLguoXnglQfhNIN1lQZ0OB1O7bKDlR+UKIpJXjP8AWBCuXBCsAueWBEuLKwrIArt4eOZV30YKhnVWY9QnUzV3gfKq5Ph0H3SauOeNOi57xV3McgLVnb8ZaxLF2g11tV45XqPaI122VGyusEg49Y8/ZMwtF2PpA24Ocs+BmVMaGCYVBbtHQKeg92BHFtqetuAPTrgYmMWVaklbK+829CUOJVketGCG3aoz1KrAkWpYxsJbnoArGO7ttQla5NZb28n4nmZ6rteCq22I1Z6YcnHylrFrsdXusYjOBjJwZUamtNSFE7tmXqeAQfhFI2rdgXvrrA8AnI+YkrpabCXtpZ2XoSD0k1HTWK1e3jxDKSPt6yKLUKL/ALcMzdSwzx85ks0gBKtaqKecFioPwBmwaMkkmvTBfYvMX3qKjKKQ+3wTJx9kaYmnSfR6j3FGGx9YOR/OUFVu7fZtBb87dz85bCnqAKyfWDIV/rzHfS9NgMMsV4HAwIMItrVguQ1eDwytljLrqfo7D1nK45a3IIl7rq2UOzMcHAbf/SAte31VoSzb1JbOfmI0w1NRTg2C1U3c+f2RbNW9vei0eRyv8oyymu3azq9Vg4yB90rsrQLuvLDGcO+f5yKhdZp+8CG8EnjjMu9Vinfp3ADDo2Tn2xQ7olRTkAeCBevxl3usBDtbYijqEUEGFLN1os/9oRSwwU2DPwMsEd09fUbgvJOMMPlJK95atq3Oy+IJBgtFNTNYAcnknbiNMRv4LLagx+cz5BlVrv37l1FbDqdo6GXuQCp3p1JBxztCkGUS2s1ivvndup7ogH7IEsl23c1m4HqxGQIMqV1ix77GLDnB4HwgApbNW9sHo+7iKWyoOTY53A9FUEQH1i5uPUKewcke3mVcms/VyF6K5/kId53z92asDrliD8oX201Ll8L5MRAuDvdT6uD4MPq/OVspsvYgkbM9VIiEtQjvN9VlTfV2rgj4yQaimFdEbw3sR9sCbVTSAstb2EdfX/nmWovNpya6qxjoG8PhFrdQUBL+ru+sHBBMeBpxu7rYSepEgWj1d7/sAS3AbvMkxi1p3mDXz4BgOPjMz30qQgvRB19Yx1uoVqV23oB1O1xn7YWHCpUc2YZyR1D8D4ZiwS1nFe5l8T90ytjUuCmpPkeB9vEtZ+Q27gX8iuc4+Eg2rRvbK2CsnwUcn5wWpaiyWOjt1GViqbjYuxDYR+lyMfOTgsQFtt4zyTmRox7a06vWrYHqjgylNemN3ed+6nxU55+MpqHuVNgAt4yckBoqmxkG0VGsdeccwn5dUqBVhGHPT1Yq0goAa8//AAn25+Uy26m0kColwfHbyD7IqrUGqwq73pnwGDJjWtrVrfVt7oFD4E7j8yYJjaKnAqx9UI5H2CLfVqWGAfsP8pbvn2E7lU9CQ39CJFXsUqxB1TAeQImdGVrSiai1i3VlTj+UlTqdvquH8iWzElLrMrqUwD0NbN/6SxGl6zQ6moBQT6zKACfeItyhdnZXYDwAAI+URazE+vdswMBcdJDVH1V2bgerucH54gHeaZcd3VYtmcLuVmOZAs1hobLLyeSxx9hjRSuxg+xzjOFaIak1kFdOSPzsnAA+PWVMKpbVITZYE4PJAAGPhGHVVPqRUzGzPQDIx8ZsVENfqVeHUTONJczBlYVr47UXP8o0w1qrg21FdQB9fcW/mZJFq8Wuz5/3woMoEtrAAYk55yhOfkMSTVVdar6gjHTnHHwxMriy0C47bKwT09VgTj5RtujRFXK8g8AjpIerT72L4IUersYqR8jIp+jAlQ96eOWZnEmtSEf6x65FFJCnju85+PEYnaNhAFtCgfYfsk2byxNV1jhf1eR9kjbXewV3vV+oygOIF+8FoCk8jptT/lE/klsy99QHlYArfACalDUqwW8OR+YAoMRZpTfUW7l62z1BiUwHTU3stlGpdD4KAMH5iSNNaG3WagsxB9TGM/IQr0racAWXZJ4DOc/zlxTfXuerUWuAeQoB4kXFVW1yN+m4HTDAgj5RorRT9Ws48wD/AEjKmtVN+1iWOAGbb9gkB7Rad1VmzHXcCvwkVxbksrZyjVgLzkKcmZ01GqO9VrXuV56H+Rjh3b2BFYMAcna2efgZe51dttaZcnkYz/ObZUXV6gLu7o89CTgASupsvpo7wtt8SVYgmMSnU79llwVSOBjHP8pZaLcndqSSpyowMn5GPAytZqbXqZUdAwyGJLD7fGN73U2EVgtbk5KsrcD+U0WI1l4zcysMHBwAZUuuStTrY5OCTk4PlxLqYk6IuFfbVXYvAONxkJRWr8jGRllC8t8ItAlNhpuetbB0RnJHwGZI0DtaLlt9UA57sHH2mRWgBq6C1atWznGSMH5Rb16vaS165x0FeOvnzK5PcvtYMK+m9OT8ZGiDuG7ylCAOSxH8sQHaeuxat7WgErwRXtyfLMiz6W9C1hcfpljkjMYjgLtrQVKvOWPDe6Vs+k2jNICjGOBgj2jBjTC1LaMHcyW5HqhSCR7zG2WYsUrVd63rZZsq3wzF6fTalN5tbTvk8kE5EZtcbg1KKn+631vbnMHwgL2janDacJnhWHT4zPZp9fZc1a1aRFU5cn874R9dtxGKmCqvVzhs+7mMruQVs73BmPKsVOYC1r1FalF7p60Hq4BwD7eTKabWamjvHpSjexG7Bxx8ZFTWanUHu9YzADBFTH7c9I0UvQA1veWDOQTYTj2QjUup7wHNtYdR4vkCZ1rXVOanC2LnJDePtHMeKRvDOF9f6ppTB+Ygtz03EuupYsDwUz8uJGlDQKdzUJbSmTuSsDafZKVi1mYi+4oAOAq5B9sadEL3V/yiOPq94GGfYBmMR7GR1zRqCniwyB7+ZNMRbRYclKg46jevj7xEdn16utnXUGqtScba+ce7MAdP3TVs9Gmz0apyMGLVtbVYFo1Nd1eQCzMzSo12mkO3e34Xptz1i7kqNWyipGyefVUL8yJF12ts5eqvHRdqMMyLKe07NwcUpn8zewz7YiptprxW4o0/HGS3GfgMS9WqSu095XtUer6q53H4StNGqGls+lXYrH+Wr7hnzBxIppsGmDAB8jC7W4+2A+7utQxe/SgbBgE4JIkvW4qC1UPXXjO0Vgj4zLpkIuG5lqKnLDfn7ePlH6jWWhMItzHJGApwfbwZEPr0yIFZaCm0E8ISD8I7S2Nfc9Orcer623Y277Zh0Gt1DuTZReCo9Y2Pxj3npOitmoWtSa3IdvzWB48OQeJLrUwDSaSzUDuu9d0G7JfBHwzJfSLqrgTU/qjq+dw9oA/nK3WalbyC2BxkZJOffiRXXVWz6hA24eVhK4kU5rRp8rXo3DKOSGGfjmXp1D2MGNVgJ6HPA9xEkX1F9yVow5AwVJEWvaNKsKW1FItXO5WfBBzIp9dlQsQJqEsstyBhvqe/EdZqDSjBVfd57h6w88kzAt2hFj2trQgIwdtoAzG13aFmWwmu6vgAuoI/lJixGnqtZ3sL7sDO1HLETR9IW2wqgSwOOc4A+OYvU6tKX2ltgXoNo593smM6jSXWYKC0g4Dop+XSXNT4bdPqqmWyuuxCc9FwT7onU6Q3IHGpsB6+sxH8pS56dG2+tq6s47xXHOPPAmlbdOad9VS2q/GFIAMfB8qaVaAAXNzWZ5KsfvkX1t9NBpvelAuSBgl/+vbKfRlexd2lqRR+a4JOfafCW1A1FSZWymlRyMpj39YGmpcEd6HtbnAc5lrdR3aBm06VuOAQw5iBq69Sfo6XJa2PzWA+Qjna6pQa70wg2n/rpJVY/ptldm60L3T8g56fOQtNdrPqDXY25uT3pwo+cebmdGa53as4PIGCPIS9ndunFW0LgqSf+sS6ha00ajUMrUd5Xj13QMPh8IvV6VH2qKjaF5RSCAPieTNitaK9oYqG4YgghhE9zWoJZSFA4bdwfZx4xKtiKNKuircVaVq2ZQzH80e6QjNcQVR7BnLCxD8CD5wSlmr/ACYsVSfVYsFHz8oj6LexZjaWGSpZvW2+7EI3aWwocBXfJzaQhGMReoGmcBc21gtneUOM+48SmnA0ygNqWcLzuHPvyYk326O527yxy5HK4LgeZxIrSVovsWhkuAceq5rKkn3iVF+nouOnFjKQcMXRnH2xKdo3OjLTTqBb13EHB9pzJTV2tU2A1gI9b1CwB8+I8ng1bKe+Y1UWsxO0uEZVA8ic4l7L1tsVe7TvDgZIZsfHEz4sStq3O0P0UqyjPwPEZaz0Ukmzutp4cbgB8YIcvc1lULhbS3qOARui9QMtWK2cbmy4xkAfKA1T6gENYLqUHiu4E+8ypsBTFKNhT+r4I9hEQuLd7oq7WYa90J/NC85kE5s3BmVj9RuOfs4jVYJTZYKFAwMnu+SfhM9tIUpaR6wHNmzOB8ZUQKy+WuY1leo2Fsj28RpWolmGqV2HgicYlX0tjujUWjYTuZGXA+UXbqnXcBddkcHKHA+3iBexe8b8lrQbGPACE4irdIUIc6lnbdwSvQ+zrLC+2hQ5RCMZJsRj7plftEqhzYbOfV7lfq/DEsSmJW6PubUIy5+qQSfbz1EY+lq2i+uwsM/V2g9Znr7SptLY+kZI5dq8S9rulJHT34GR/OaZDVrUfqANjgJyPlF1rarmw2uwc4Kbdox7PKVqG4Fndm/3VbgfZHCmwKAqkqxyQp4mmcRci27Qr2AD87du/rE0MVsbJssC9AwUqD5+yO7wKzbqyxA4O3OPiZS7VOXPdJnI6gBc/IS6itjGwB3d6yfqjaOT7IXYcbbLQFUetnj7ZBtIwz02569B9kUmptuZttTInjvx60InuK6UWwWNyMhVzzEM7WDNWo7pgSQtgOT85oVlsXZegDngBj94kjULSBWW2J0GP5Zl1MctLdYdV3d1wbJzg54+GZrNGpzjcCuPzCQw+OJqe/T2WDCh3XwZenxMuGzUGZjVk5GWxumtTHNbTWrZlKt2D0Zjz8YyvV6lgwWhUIHgM8QbuNPqGazVVVg+T+sZRq2tDhWc19VYvu+zGJdTFXaysm22xAAOASc4+PSUp7SosUba7Sw6mpM/0jH0w2Vob3rIHG/P8h0jDpjVtQ6hyeuANuYAus/Jhqt6+W7HJhUbbLGNqWZC4y2AD8pavT93a9ltqtWRxtUD+cuyCyhgrWbB1AAfPskGdKSN+ypdpHO44EdQwuXuxb3bgcbCCZhOg0iI1iVmvnO60YA+cz6enSNa3d21bj1KpgfMSjruz7e6S3btOCytg48ZYuigE2gkDJ3MMmcG3TKbt1JDkfWLHjM0kAqa7jShAG1RZhj8jLia3nUWMx2UGys8HD5I+EDYXKjuS4H1c5Xn4zD9GKJ3unsNaD6xNjj+sizW2LWClxudRhSrnPyEg37Ldn5M10sx5bdk+6KAW893bdcp5H1m59xBmTve1KwbANpbAbvSdpHxE01F6MerS7OM9R/0ZQhqaK7wtmqKkcDdaePjmbTZp0r2nUCwE/pMSflM41Nr2bRpdOj559cSzvffYRboVLAYy4gO+mpSNobaCPVyGJ+2KrZHs3PqCp8AoIz8cSi2a+ksldFewLk53D5ROj1WtqsdlprCDk8niEbjZQfUNqE5/O9YRNtli7VRbbcDgivMcdZXYq2Ed2c8knA+YMXZedQR3d6jA/RLZ+MDLXq77rwrNqE2+NgAGPlNFYtZ8UpU3iSTyfnFpelVbJdqtpzwdpOINrNHZpy51GWTxfIJ+yBpYvlUa1VHiDnBlgwc7DbSc9VByT9s51WqruItR3uYH6u8jE3HUaara1yoh64wMj3QRV6a+8B78YAwas4z8JPfNSuyrLHqoUDH2CQO0NPZbipqwpOS5J+6DvTYGZqabsfVYYYwGM+oYju7mUnkg2Nx7MSqJqbM4vyQcgbifuMzafv1L2Ba1QeAQgS1TpazOaztPG5X/oTA0aiu6xO6FntbKlgfmYhbitvdfSgT4oKyM+6Wsrq47phuXzPPyEq1VWV7yxSw5yuQYEszO4WmkIufX3YP9ZYCoOVLpg9fWwT9sWnZ2msfvF7xf0vy7CRf2f2azKtqMx6+q5YmFyHfRLSzBGJq8QMDHxll0qVqWrSvvOpLMf5zOtOkTaNNpEAzg7nZSJrsFLp635MjHrHn5ZkCbrNcbQOdoHISzPzjM733te6nHCMoH2nrLu4JOx99ZXn1epkfSkavfnIH5rV+MaHIF35WnIA4Ygcnzi77LKbd1gRaz4OQJQakWt6961lhjBXb/OZkoeq62y6xWRj6pZAwkVqXXDBcs2B1wAV+csNXTq14YYzziLextuDZWyEfV2iZ0vWte7IpGTkBgBxLg0X6uio91buUAdVYr/KVp7Q0Q4quqyP0nBPzJkrrNxVKmRj4qi7hEvq7VBDaZLfaSq5gW1NylC9epcKecg5x7ZZb9PXWpOrW3P5xxn3xS1G6oE6dal65VgR9giqarVt7vvrDk+rg4C/AGVGuwu9oyx7pej78Z+Uh66e83isd4R16mIb6Ut3d9/WSp4yOT9sjUWjevrNvX/cXrIHJSmWcUlz47kBPwxILIjMXyB+ias4+QiFOtYDYEYf74AP2S636l0Z9RsqzwG6H7ZQYUOGGnAbqQKwARHmwMNrVsgA4JAz9kX9Ip4/1mtmHihPPyirLLKQXTV4J/NsfI/lIp7VU2oHNDFl4wq4zJdWVvydaV7cAM6j+szU/Rlx3tmyx+cLZx8DNQFdNOWazK8gnOfszIGIRgmx1cH1eekRYqNqADQ4YdCScfDBhRatwb8rxk5Utz/KKs06I51FOr2/8VuR8oVptsbcVNdSggetnH/rLJaaSCjBgvUY6fGIa6xcCxty4zuLYHzgup0djbjaTgZD1sdo98itVlimwWmss2PrBM8RVth3B69CtyD84YyPlIfWU7lzYrDHi2CfvlGv0bqEFxRm5OSVPykwPex9RQVZHTPlg4+MzUaXS17rbEJdDxlRn4xdrKlm23VXJUuCGFmFHskpbpXt/J3Vbf02GT85VX+k1vfsWtcqPWKkkfGNOvqQBRqNOCOCCRzLEVOm4at9nssInMd9DXqG9WxrPBvH5yZqO0urQ0+rZXkdOTF6i5GPqWkWjyU4nLXtT1SlltysvQ2VAxlNuLWS16yGGdw9QiMa0822NeuX9dfEj+k1h0KgZa1wMlSuMxSalNgG8Hw+vzKJqUTd3bFCfzSckyEaO8AVm7sg+Cj18/CZXsuZgbLO7XoAqlfnxC/WXKuSlO0c+u7A/yll1f0isApXsJ6Ak/wBIA/aGlrXab0LYwe8PjLr9JFQsqdcMc4AGJNYqFx3Cldw6bOTL2GsNlanGOjKh4+MipsdwQSLFcjBYWAfZKkHAHeKxbkb16yrJW+FZyT/vAH+Zk2PXRWwsvRWxwr8Y+AgZm1ViWMgZ8Hx2dJtK666te41FG3HJOTMlV7HBa2nHhtr4P2S1upVj6+oCkHotRIx7IpDDornIF+p0zL47VwY0aEB1XTvUrDk+qAYg9o1uy1U2M/gN9LAfYJpezUCoA1qV/wBwHJmfLXhda7wwYMruvG4jJxHrXqmUb7CBnG0rgicyijtJbO9VfUP5rOQR9s1rqNQbCtqipRj1ltPrSVY1WC112EtwOC0yPW1S5utWoDqSf+UaWopDByQrcENb98zldIV9W3qfV/Kk4+GZFWoJ+tRraSp46f1l3NgIFwQZ6OCJFZpQYsqb2kqAPfKag6NRkaW9hnqlZIPxgcfT6jTu7Ba6DjjC5H9JFwQtha7kx0Ku2JYNsVlS6oEjlcscyaNVbRaBaHXP5ynpnx5nRlbSh0QuENhPOHs5+2TWbM973QrI6q1mfjgQGltzvFrsGPqkgHEm+l87z6xHJ/J5kELq1ThgpOfVDHBMcaXZldagN3iLMfdMyWPqcHKKEPG1CpjXrUkf7TexwN2SJUTePWFwQNYMAHfv+WRxNSm2zaNi7erFmHqxCUgVMO83DxIySPhMii4l+67w2eJOFB98g2WNUV2Kij84kck/KNpKEMe7Yj6pwmMic0W63b3bAVp+kK2xke0R9F9Bqau13YMM7kBAB8jmUaH1enrfuCrdOj18ic+ztHToi95fZpnyQD3JA2zVpjp2bb3Y4OAWcH7Osea1e7F35UKMKAoGPdJ8K56draQMKALGGP8AadzgGakNVid9QyIqj1jnpKihje7F3WsHgNWCfnFmtayK9JRjGWIJAJ9sqVpVNG+GoYB+mVXP9JLJWid8AK7CMFsc/CJr0escd+xfb5I5XHz4MatrVrtXSWYOSDY6hf5wYXvo7gg6uzeeCXxzz09s109nqHUJSQpGTvQesfnMauyqW+i7GPJ6kY90bXqlU7qeGA6mtgB7smS6RptpoyEexKvWzhFx9syWMg1Cdx3Oc4DEBvszIc6nujeabbiePVTAHtyYsLf3OWq7ypuFA2gjz6RIa6wvuUY3qHK4J3hefdEXPfUu0tlhypDDOfj1mZLhRVtffs/VrSePiB1j6/pFpBsSyqr802gf+smKtpLtTaGOq24b1QjIM/8AOFqu2qrqr1ddTLwQ3j7MROl1V92s7raz1IcB1rB/rNX0MO5zbsAP1awMt5Zl+BQr2jprT3BrfPLlU9X2cRpuuw41YStiPWZvV+HnMdjsmt7pb2RByUeytcZ9+czXWCayya0m0eCsrSUihratCq6nSMrY2glsj5mQibdSiUanvS3VUUlAffLm643APaGZvBQMmNa8KcYekKcZ+sCIVWyvU6s7DRk14BAOB/OWGnF5FV5VkAwzV2Ek+zBIk2G0Kq1lmJPBcAfLMW2luL2NbrDUoUZ7ypQPnIYbboPopA0wRVJwA7fWEnS7G3hqlFmcEc8AePXmZTqq+9Aq7QGMYUBF4kNqLyxarVV2bMDe1YdvhiPIY2s06X2V20WD80GsOQf6RL6js36Sy9xczDnjTtj4mMTU6q7UFrNNqDtABtFRAA903WX3U095U+4rwuVwffiAjS6zTHa9en2MwO1krbj3iZ79RTWTXeEArblmqJGflLWa3U1srPZWoI25NbuAf+IRR1l4ctZdSUHXZpn59hyJcNadLb2ea8aVVsdmOVCkBfnNhtuZ0LLXp9uNp+tkezic+jtBawiOrFCfqdw67h7OJS3Xs9rVaeq6kDp+TY8HwMYa26ntDU12NWdQli+PeUBgv2zn6LT61NQ91XdIrEECvaCfcCJu0tetrB+kVUCtmA+oM/LwldY/d3CtKXqrPWyhTt+OInjwl+2uzWVbxVrBUzgdHROR84rU6p6dtaUWUKhyFrAUsT7Jhr1nd+rWRZz6oWrLH7cxg1Sam6w2AGwD1R3bhvnGLrdp9TayMzVNufIPe8nEba2quZVSu3ulGGKpw3/KcV0sT8oNBYWXlTZccf8A2niKTtDWXKRqKmQo3quikkj3mOv0nZ3ajqFawMq1AEYcAYI+HM0LqkLggkeOMePsE5ne6ZmrqW/c5XOG5Y5Psi077TXOTY/eNwD3m0t8fKZxrXYbtIsr1qltIAG42J1HvxEXal8kozbMDII5MyDte+tkR0W3JxkWd5gfCa01lWoqPc4QnOWdenvzJmG6QO0NJUx26qqpj4DBYxi6w+qpvr2HLA7iCM+wxK1U6NiKujctZt2n358Zos1TMi2Jqqrc87WwWx8+stE2a+vDnDWooA3FiF+R4kqV1CDdSli5yo27ce7JiTrbdOyo1L7HGSTzgfDiOrarqtlbDHqlW6f0kVAVzZuZfVB24wT8hiW7sN6+m03dbRybUAY+0TH3naS2vWipYhBIBPrKPacGXrSwUs5U3WJ9YJzj2c4lxNdBab+6YuNxKkb+eB546TOl1qpkaislTnao5+Ex/SDrSyNp7DVXj66EMD5cTV3FwQOznYq8d8fCT4+V/wCJtsfUEi3OWTggbYuyyvTAbtVRz4M+Cfh1j2qrKorfWzkd14n4xVty6O1Rdv3MedtOefaQJYlTZq6alQvaWJ5UI20j4S5dzWDp713McjvW6fdMjJtsJcVu7glVsTJGfGL1VFgpRHq05boFALD5DiayM66VTa21mDWBx1KtZlT7pb6cvq10UMMc7RZgH4Tl13ajTJ3dVLLtPO1Nq+4EmFxGo1LlkuGT6pFgGPtk6r2dNdRaUy1VgGcbWbpEXa00rZvZivgR6xx5cczANXXVeK+4uIY4OcgfP/nH7VuVkKMifpIdwMdU1NfaFb3ZroZ2Phz08+Y6zVLWoFyhUccADkH4SNJVUnqVhWdSc5faP5TO1moFnqqobOUKEnI98v8AwPbT20KuoqptavOMhsfDBMx36++yz19Ffa+PzUYlR8Zptv1R9YLWGwMAkkH4eEoKbmZ/UVFOOaz1PlxE/sv9Mun19hJr+j3uBx61Z495M1A6gfV0LbenDBfjLtUyj8oFJXrhjzEutq3Juq3q36wcn5Sos7WsqsA7FeCrcDEg3WAqj6LezdPynHxldRTTahXYu0eBB4+2YnTUK23Tp3fmQQDiBsvs1K3LaalUDgqLcnHkBB7VUqwqKkHqScj+cWHLVgWYLjq2QcCOYj1XG5CepDmXUVt1NlT7soa8jnJBz7pe3V2MRU4DbudosGfhMrmyxT3L4Ynnk4+0dZauwAmuy1TYgz9cmBoc6hkULWQQfz7dzCZy9obY4ZceLbcGQLSPFy7c4DnHHsjBcxrG1bB5tgEyxLhVmn07OCahac8AKgH2Rwr0XdsqaZ6m814PzirLhWPye6sgfmjlvfCvU2msAb8jnLsPsxG0yGaF20yNl3JJx6zg5j7KxYnFSENzgtj+Uziw2OGDkuOCAmR8jG2O20E71bH5i9ZdTGXU9jHbvUXA9dobMtp2DIaWrsXnHrhhn7I7v1eslS3B5wCCIV3GxiHsPPjnpGnVSzQ0PUd+jrsPQFgP5mY6dBUC9R0fdoTnAtB+wTXbWy2bsVkjnd1PyxGrexsBqsB45bhTHY6kmvT0VgjSd3jrur4IiTRo7TlNIpA53phNp+M3i4rapOeemWkWAMCbFUn38R2Orn1PX3wYaOywj6uxlYfHmXs1ltL5+jWVDxXAP2AzQLr1tVVSxQeOgP25l7CwcNhdw8QeZdTGdrqdVUyuDsJyMV/1lVIpTbtyD9U8D+UZbdq8/kEOD1Z25HvlzaGoDN+SY9SPvjUwpw71hjSNo6AMQTM9iLc4ZhZQq/nZJx8MTTQ1QvJF6OfBe85H2y2oXvWBVQuCOoPIjTHLuXYwavW3tj83gZmzul+jB3rcoww3rF8fDpLWb7m+jtpm24+seh+2SNIBhalCbeWAJz9hl1MKqso2bEFli46+X8pd6V7llVb1x1AOB/PmVt0hvUJqFQbTwxODF1dntTYcWqc9QzE5+caYYun7xQqFVGOnI+cVbpCyMlttKADwDE4jV09iqfVAbzDxep0+pLKBtUHwLAj5S6mMNHZ1emfcurVgeoFOTHWaDfqMlnXoR+TGD9s0KCwIetWaoH6uT/OVorDOLbqhYeOdi5H2yip0dbXbq1Zg3BCMFA+U1JpBVVtLWeR2nMzai/UhQ2l0pAJ5PAH2QXVapOVqLc4ISwcSeQ52qQnNmFA5PXMq+mqcKPywzySWwMeyW/1i4FjXVSP95ckyz12msFNSqOB1wpEBa2IunK9y7ovBOzP9MwXUU1sD9IQKeo7vP/pEq12nG+zXqT4qlWcxQKO5VBU7HkHuSD8eIG2ynS6uprWcuMcAhuPtmbfoaqyDus29AK2OIVLriCthqZendl8cRpqurIVBRSWGFZssD7oGNbrGuXAK1+Gacf1nRo1DuCoV7QOm1h/KS731HH5MsAMtjiS/0sEEN1GThQPtgWv1oqqFtlD1+BLCIOortTdUDeRzsyP6yVscgtdcR5KPW/kIhr2awmpUQ+7BxAc2pxUtjaI0luGJQfzgb2u0+2hCVHUk4EWNVbZ6vfE7hwCGwPskAuilLlVrB0flh/6Qfk2lEUd5YuzbwDt3ZlNRaliHAYvnqpwf5x6m+xDtZAvhuOM/ZFGnWVqzd9UcngsmcQK14QgIbDx9U2YBPzggd3JvK0sD4upPylTV2grhgaLPMdMe7iFZ1VmVtWjg88j7oDe5tUb67xYoPHI4irdPq3XdkE5zhW4zLg2d6K0X1QOO7+rJsNtI3MVKjz459kaIVr6lUXBG/wB4HkyuoR1TP0cNg8jdzHrYQvrAuAMn1hF5Lturas7vzSBlY1cYFFZfvO5RLB9XdYSflmMsd7q/y+kc46eGPhmb1DbineMM+S8GLtvuRO7SiwH9MsCPtMmqXoaErX/2VVJ5Hqjr7YyxA+SKUDnON1AOfjFUL3vOp2XAHwYEr8zNaqQc1PX1xjwkpI5jaNTYveppFb85bFC/KbDSErIqOnRkAyS20j5RtlCEm08WD6wbJX7Yo21WNtq7oOPrYI/6EKsgvNRWq2izd9Y78nEqSvebXXTAEYyWHECUowtq+o/QICSTE22ItKm9aiu7jKEkD4ZgTZfRWuyq6heelbiLa0GwZp77JyWPIx7hLU0VaqwNUbFC/nLSAPtj2W2kDaQrE9DXgH5S6WM1Yrsax0PqE/WA4kW6W7iynTV3jGCdoUzdvsdfX0tBJ8d3UeeSIkaapwbBWAfDYRgmZ1cITSV1uN9CjjkBR198dqaaV0/5QIoPHFWc/KM7phtxpBV4FxYox7pp2IcLcHtGPzjn+QjTHNpVFP5Kh8eLGthALTbbtcX1vjqeMTpvUjoK1ArXPHTn2dIttGucsMEHjKqc/ZGrjOuhpU/lHBH5oL7Tn48TKujK6ltRTpFv5wT36jHynSCuX/KKHRv1fX45i9+mFmEvSmwnpkE/GTVJtbVWgpRp0qOeu8RR+n6TaqvUbG/8Rcn4Ymi5SLUK1qzg8Mhb7R0jTpqWw7nu7Ccko0akhVLarUqVsCuT+kQcfACXFWu3HvUo2D84LgiMajTK5OLm3jBdMypQ1VNXpycY+sbMSauL2Ulk32JWyAYO7j+szXV1WUrUgqCjjaWJGYuug3WYZrksH5yXnH2iazon+q9tthI4Zhn5x8KyU6PULZhNLpQp6NtI/mI09n69HKnY4bwJwB7pNekalyA4yPJG5+MedP8ASMC3TFtvG8kZPwzGmEXPfpylNaZfxyCcR++0VKLkppJPBOIV9lVb9nc48ch+flKvo0A+ozgHkNu+wSbFxYaqhbSpyp8GUHB+yOOoyC4vBIGMMOBEimxq/wAkqjj80feJQMwXuzWyc8krkn7JPAdZr1WvC2M9hP1VDY+eIh9ZqQwOadufq95g/aJFoRHUG20v4YqJz9mI5KcAMUoC+LshB/lJ4Xy0BlRDZur5Hh6xizqNOz7RfnI4QVcD7JYaWksO4dwfDBwPtmcow1WbabCFHVWBH85Ivwcaabau5DW89fUJXHv8JgXT9oVagmkgheACD/MTTrTUQLDTcrNxwxAI+Euukf6MGGnZq85/J2c/zlPlyK9Y9qMClpdfDuyB8zI1HaG5AgpvNg/MCE4Pv6RNGtuLhAVAY54WdBU78kOx9Yc4m2SRqLwu5wasdQ4+7MSuoqLNSoQFhnnoDKanTrp9P3qs7EHOHOQfhH6ew8YVQGPIA6QKPfqKqvyNhx0JVesslrCxRbZdtbnLVD1f+XwjLQVPDEHOM+Pzl9oOmO/197DO7mEKGrrNrd3pbLCPrMlOOPeZat1tpCPTbjP1Au4j4xq6bTswbuVHHQE/fHGpdynkk+2FZN9iVlqa9QtY6ephTI1DrbQgt0r1+AHect8BOrbpKxShOW55BPWK7pKnKVjYB5SaY59HZaVLvWssG83xHWfSa6gtFFTgfXUNkfPMtQe9yH5wSc9Cce6KuqQojAFe85YAnGZUNYsoVn09ox4JWSP58yfpLLYX292D9Y2IRg+2cmnV6m1rFOocKGxgHynQrsudcvcz4A4YA/0iw1os7X0/egfTtMHxyN5A/lIv1lOpGe901gz9XvOo9nELtPS+l3PUjEkZJURtmmpNFSrWtfBGUGDM+GqzVpQjm56qxgdRYPkOk1bqhWm21SOoBY+r75CadLaQ5LgqOgc498ZqD3Gn9T9EcmEZ/pp1Retn7xD0KuMe7GIrSIL91d2hC1o3OTjP2R6MQhbqT4kSl+s1ChgLSBkHgAQNTYpGKa+4Ut+a2YBgOVqexhzw/IPtyRMo7R1LaRgzggEDpEsEfVCp6w4PJZiSf5xi10FtFlbC6q1at2S+QDn5yyaam+nctpbB5Q7S2PhOMlY015NJ25YjoJ0LrXp3MpyQucnrFgu3Z1DbkGkqarxOV3A+3PSV09WnoretaFpPABVRnPvxNFRLaZHOSbB62TnMtqKUrZdq9RyPOTQmrunsDpqSHPBVCM/ECWvpbapbUuR9UNtK48/GaNNVW4RzWgJzwFAAme9PyxXJx5ZgGl0ux1KdoP15w27j4x+r09erXjU6Z6xgk2MTk/GJGj09zMLa95VgASecYlNXQlFNYqygdseqcY90K1Hs2zTs11bUd3jDBlA+2V2VJo8tblc5QVWBWGZztRplfVpRY9jonKhnPE6lFAsstJssBRcDDYipFK+609Ya/U34zgKW3/aBFMvZeoVFag6hgTnunOfkI917vtJFDEhTtGeT0nWp09QS0mtTx4iS3PKya87qNL2clLJRp7EBA3YY5HzMVp6Oz66gr6jUhvBTWzKPiBO3ZpNO+o0w7pQNw4A4nM7Q7Su094StagK2wPUEs5bC8TE1HYZp7qrTW2W1ngmtgvtPMY+lqJUroqVBXcQnJPtwZvFNT6IXmte8s6tjpxOdvd60sZyWB2g4AwIlLGYvVXVuOl1bbXyzbMAD5zUvcFkNVNjV8naR6y58euTENq7tPcUVgQ7DOQPlxOnQi6jQPc45PUDoYqRTvFrqDWsayox6tJHxzmIup0K1Ft6u1oy3eEkezpIS/dpnuNVZdLdgJB5E2VMzaqutnJUqZNwxxL9VZU6mrR172wu9gQB7MYj30OousUarUmsNnHcnaPd1nT1XZ6V6E6g36h7D4taSPlGVdlUsqOb9Tkpu/wBsesvY6sdGj7O7LUWd2GtbJ3WNkk/GTXqtXqnsVNIyAH61gX1x7I1qEs06s437VLDdzzLaEd7oWsbg4JwOg5jVjFqtDqlUMa1WtuCiIoyfhiZh2RpbnUXV3XHGccHn3gzrLRX2g+oXVL3ndfVJPTpEVaDSox2UqvrFePESzl4Tqt9Fqr0pQVM1WR6oAP2RQ0GhtsxXQa9xwD3a+qfbg8fGPZa6tUta0146gkZI4jr3NVdjoArBgMgY4mey5HOrooq1DFu0LLHDcA+rj2YHWbKrtM+m7lsC1SSM1kZ9nImXV9paiqxlGxtqggsuTMjau9ldu8IYDcGB5Bmvln4dZGpQsrOW2rwi1EjPwGJnFNFlvddwo5wW2MC3/XtnOftHVJWrm0uTgNu5zmX1GptqPeI+0scEDpiMNdHUdn6RRlrwjHjBsKY5mqqzR7gialN6jpVbuz7/ADnmtJY+optsZtrq+0FQOnxk03W1W7q3CuSRuCLn+UvXwk5PTPbQFay/UMbcHNapk/ZMj3tXWbdPXazuPz14HwnNTWW377bAjPUmVbaAc9IVX2XWYc8OuWHhmTMW10zdq7KUw2MrztXgfOY2bTd9YHXvbV6HaBj4TVVRXZoUsK4YkDg48YW0pUHsXO4KeSTLE+YXnY2wio143MzDP85Ve0NOVaoL3qjOxqkwvuJMV9JsqpDrgliOG5Empu+1AWxVYKMgYiDQ2HLDuHReCdrrk/1mfUN9G9ZNPrL84G1gvyxJ791DOoVSrYGB0lHueqvcp5PJlQ/TtuZt9a6fdzkj1lHt8I0pnaVVAzAgDzmHR3Pqre6tOVzjp1E2tpUpVlRmAUZGTkjMiqnU6tG2vpzY2MfkwSPmBF26zVKhAov2g5wFMnNqXFBqLNoB44GfkJmSte5e/nvAQQ24yyJrWupdgRZauWH5+c/yikNpuD0sHNfBG4gAx1dFdS3WqgLqudxGTmYNWwpddqLmxgWPPOYNrfZexBdigfGShHHzMrTbYdrFxtxzg5jbdBR9FrsO5t+MhjkfKVprFd5CHAHhgY/lCKYVG7xxuyc5xiQ16FgmwlevXIxLXrjODjnPHhK1M1lKqzE7vVJ8cQq4tWnlO7QOOoXd8JhvvvZCn0FLEzu3M4E2d2uG5P5Ppz1mS9iKGfJyhGMkkSpTaWNtYYha8cFcnn75AK1ttRdvOSxlNOovrBs59XPXpHIiBRVsBHJyesqFavStc1bUXbSR4DAP2GZx2ZYG/KaqxQPqqtvT7BNrgd8UxwBx7JarT1N6zKGJPjGpi1RqSjurGG/w3Pkn5xVldmAFValz+cxyflLIQbbKtoCjpjqJC0o7Gs5AUZBzzJq4nYSrVlQAero+C0SmgNdmTZaQORh+CZdqQ1P13U56g8xfcCm+vDu25udxzAs5tDHFeoXPUgA5+2X3tYAHq1IB4BB/pmNuTYSQzdM4zMS6y03mshSvHhBhxXuaGLNYxHPrHkD5ylS23qW3MqAcByR8iI2wZLjoF6CFPKAnkn2yhL5udV+jttHR8Hmaa6FA2Z48eMfzmZGNtxrJKjdjK8GaETba2GY4XjJzCQu3s+lAWqZsnnAfaJApUUq7FrFYZZGwcSu4s7MSTzjrwZpapSoOOg4jTGezS9nkC5KK7B+kqAkGSiByAhsIHJByuY4juyxXqF4lEJOmViSSx55jVR3d2WIucbugBHH2SneX6esqpN1h+ruUDj3yGXvAoyVDD1gvGZl0Okpe/cQwIPg5lnlDPp12/dfp1QqM5LqP6mQ3aOpbaU0jnzbcuP5xWvXYRgnx6nrGaS4/RmBrrxnptwDLiaQ2turPe/Rtq84YFTz78xVut1V1Tl7aOBkAkn+U06y7ZQNldajHQLxOXb2nqBYtRFZTPQoJSSrV9o3oiljUqjovKZ+M1JrdQB63cIG8efuibNTYyKrbWVkztKDAmerUWOFUsAoPQAYlStJ1GX9XWhWx9XaVHwj0Wl7FzatjMMkHOCYu/SVFC7DcykYY8EfKLRVSpjjcSccnpCOpU9mdtXdlFHjnEw3apbyK2cbsnCBTj+sVpmCrv2KWB6mbwFstq3KCc9cYMFVFdj1V2JYxYeBUEZ+yQq6vvHNlr2sRg1j1R/ONWim7UNW9SlcmZNRQdOxNN1lYzwoIx/KTTFCKKD376DDA43CwMf5zdprqWRWFDFfL1ePhmV0feNy1znnnpz9k0rp6nL1sgI69OZGvKthWupSiI/U7RXiTSH1CFnqRfEflDkfKC6ChNX6oYZXnDRz6Za0Lq75A6E8SUiu+tUByvTkCzkfOUULqHH+qglejEYPzzG1oGXceeOkwvcatxRQCPHmIVpu3oSRQ1jHqVsxiZGai1sHRvYV/3wCPjmaa7X2FsjJGc45jrRmnvTy+3OYHGZratQyV6VgGOQr254+2Tqq+0WZSmmqXjHK5x7Jd+0L+8CYTBHPqxD9o3pZ3A2lD145lGmuzV/RjXu3WY+uo24mYt2kGD11F8HncVGftjn1TUmtERcHzJ++WXWWOrblU488n+sEOSztF23bKK1A9ba2cQbtNFGyxwz/H7pn+kvXa4rCJnxVcGPFRNoPevyPZ90BiNbYrshqwfrLtwT8Yip9XvKV30Ko868kTQyCnZhmfdwd5zE36evu2sQbD5KBj7YBbXqkw7XadmzzkkD+cco7/AGd6w3jptB/nEaVEer10Rs+aiZ311tVjbFrXacDC4gbmrFR2rXt8clWOflF2X6pqyyUhQOpBx9kWusv+vv6jp4R6Ow0vfA4IPQdDIrMuo1LDBtxn812Ckx6ra1vOmrK7cDHrD5zm9oaq23BJUYHgomWrtjVVqqqKwF/3JakejatgcsawgHReD8uZV9OgwRQpbPXaCfsmKjXX32V7mA39doxNz04sL94+QPPEw1Dn06naGrTp4kjPyir9LQSH+qceLHrCkCwBnG4+ZmnAatiRnA6eEjTJl2Xajl1HDblJ+2SmnRKzvanDdMCONY7tWBK8ZwDxFaipa9MHXO4nrKiLdPcuFZHtUdDvAxLU6apAXsoO3rwRxKaTUWujKzbgAcZE37AK1cZDEDPMmrCmrOD3SqB4AnmZ2D2nbtX3iw5+RjmoqclWrU5BOT1mRbO5t2JWgAPXbzEKml3W41pbaCD0UIBKnTW3WPm50J8yplWtavUoBg5PiJ1kJfrxx4cRbhIx06dtPlXIPmVUcy1ybCGO7aT+YoJ+zmQ9YrZWDMcnoWOJN6h3rBAAYZPH3x+RbvxWSpaxmH6SsM+zMobLtVxsNXPXd4fKchu0LqtSyBayBkcpL6bVuzFgiKx6sAc/zjF10xWFG1q63ZfEuCZKWipfXsZT+gzAzIiB2FpGGPiBNSILHdXO4KM885kCL31F2517wp+jvC4+IMhNOwUAtagbqO8H3znJ2jZTqzSlNIXdj6nM26jWW11q2Q2fBskSo01V30WBQpZT1BJyfmZpau4k5ou3Hoc8TlabXXMxf1Rjoozj5R+ptZ9GHYAnpJYsa7b9WlOxdKXPgVtAI+yIN3aT7d+kcg9f9YH3TmIe5pd6htIPgTNOm7RvuCq+3nqcRmLrbi7Z9V6geu+/kwa/UqNlbq2Pzd4/rOdp7rdRqWRrWVc9F4m961rOOWJXGSZMJTxq1dVF6LT4glhyfhzKVWU94Vr1Cq79RtJHzAnnK9bfR2m1VbbVHlPUaHN1AawliPEyWNTylNPrF3G61CPDu/KV1YtFYAcsBxk+HyPMxa/X36XUKKioB6grmP0Vj30lrGyc+Qk/sf/Z";
const SAMPLE = {"head":[],"rows":[]};
const $ = id => document.getElementById(id);
const KEY = 'rowseek.v6';
const mem = {};
function save(){
  const o = {ver:15, view:(document.getElementById('view')||{value:'h'}).value, all:(document.getElementById('all')||{checked:false}).checked, scheme:docEl.dataset.scheme, plat:docEl.dataset.plat, biz:biz.textContent === 'My Business Name' ? '' : biz.textContent,
    bar:docEl.style.getPropertyValue('--search-bg'), btn:docEl.style.getPropertyValue('--search-btn'), btnInk:docEl.style.getPropertyValue('--search-btn-ink'),
    wall:docEl.style.getPropertyValue('--wall'), wallColour:docEl.style.getPropertyValue('--wall-colour'), auto:(document.getElementById('autoLock')||{checked:true}).checked, card:pos, notes:notes, active:activeNote};
  persist(o);
}
function load(){
  return (window.__STATE__ && window.__STATE__.ui) || null;
}
const saved = load() || {}; if(saved.ver !== 15){ saved.card = null; saved.ver = 15; }
document.title = 'RowSeek';
$('appIcon').src = ICON;
const docEl = document.documentElement, stage = $('stage'), card = $('card'), grip = $('grip'), q = $('q'), biz = $('biz'), stateEl = $('state'), out = $('out');
const view = $('view'), allBox = $('all'), pager = $('pager'), pg = $('pg'), prev = $('prev'), next = $('next');
const pill = $('pill'), pillShort = $('pillShort'), pillFields = $('pillFields');
const settings = document.querySelector('[data-panel=settings]'), notesEl = document.querySelector('[data-panel=notes]'), ed = $('ed');
const autoLock = $('autoLock');

/* ---------- helpers ---------- */
const esc = s => String(s).replace(/[&<>"']/g, c => ({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;',"'":'&#39;'}[c]));
const norm = s => String(s).normalize('NFC').trim().toLowerCase();
let toastT;
function toast(msg){ let t = document.querySelector('.toast'); if(t) t.remove(); t = document.createElement('div'); t.className='toast'; t.textContent = msg; stage.appendChild(t); clearTimeout(toastT); toastT = setTimeout(()=>t.remove(), 2600); }
function clampCard(){
  const s = stage.getBoundingClientRect(), c = card.getBoundingClientRect();
  const r = card.getBoundingClientRect();
  if(!pos) return;
  let x = pos.x, y = pos.y;
  x = Math.max(-10, Math.min(x, s.width - Math.min(c.width, s.width) + 10));
  y = Math.max(0, Math.min(y, s.height - c.height - 6));
  pos.x = x; pos.y = y;
  applyPos();
}
function applyPos(){
  if(!pos){ card.style.left='50%'; card.style.top='46%'; card.style.transform='translate(-50%,-50%)'; card.style.width=''; return; }
  card.style.left = pos.x + 'px'; card.style.top = pos.y + 'px'; card.style.transform = 'none';
  if(pos.w){ card.style.width = pos.w + 'px'; card.style.minWidth = '0'; }
}

/* ---------- apply saved appearance ---------- */
let pos = saved.card || null;
if(saved.scheme) docEl.dataset.scheme = saved.scheme;
if(saved.plat) docEl.dataset.plat = saved.plat;
if(saved.bar) docEl.style.setProperty('--search-bg', saved.bar);
if(saved.btn) docEl.style.setProperty('--search-btn', saved.btn);
if(saved.btnInk) docEl.style.setProperty('--search-btn-ink', saved.btnInk);
if(saved.biz) biz.textContent = saved.biz;
if(saved.bizSize) { biz.style.fontSize = saved.bizSize; const bs = $('bizSize'); if(bs) bs.value = String(saved.bizSize).replace('px',''); }
if(saved.bizColour) biz.style.color = saved.bizColour;
if(saved.barShape) { docEl.dataset.bar = saved.barShape; document.querySelectorAll('#barShape button').forEach(x => x.classList.toggle('on', x.dataset.s === saved.barShape)); }
if(saved.view) view.value = saved.view;
if(typeof saved.auto === 'boolean') autoLock.checked = saved.auto;
applyPos();
if(saved.wall !== undefined) setWall(saved.wall === 'DEFAULT' ? WALLPAPER : saved.wall, saved.wallColour);
$('sName').value = biz.textContent === 'My Business Name' ? '' : biz.textContent;

/* ---------- data ---------- */
let db = { name:'', bin:'', source:'', head:[], rows:[], keyCol:0, created:'', size:0, n:0 };
let table = [], filtered = [];
let sortCol = -1, sortDir = 1, page = 0, perPage = 30;
let lastSearch = null;
const keys = new Map();

function buildIndex(rows, col){
  keys.clear();
  rows.forEach((r, i) => { const k = norm(r[col]); if(k && !keys.has(k)) keys.set(k, i); });
  const kn = $('keyName'); if(kn) kn.textContent = db.head[col];
}
function draw(){
  out.replaceChildren(); stateEl.className = 'state';
  const t = document.createElement('table'); t.className = 'grid';
  if(view.value === 'v') t.classList.add('vertical');
  if(!table.length){ if(stateEl.textContent === '') stateEl.textContent = 'Nothing to show'; }
  if(view.value === 'h' || allBox.checked){
    const tr = t.insertRow();
    db.head.forEach((h, i) => {
      const th = document.createElement('th'); th.textContent = h; th.className = 'sort';
      const ar = document.createElement('span'); ar.className = 'ar'; ar.textContent = i === sortCol ? (sortDir > 0 ? '\u25B2' : '\u25BC') : '';
      th.appendChild(ar);
      th.onclick = e => { if(allBox.checked && i === 0){} sortBy(i); };
      tr.appendChild(th);
    });
    if(allBox.checked) t.classList.add('clicky');
    table.forEach((r, idx) => {
      const tr = t.insertRow();
      tr.dataset.row = String(db.rows.indexOf(r));
      r.forEach(x => { tr.insertCell().textContent = x; });
      if(allBox.checked){ tr.classList.add('click'); tr.onclick = () => selectRow(tr); tr.ondblclick = () => openPopup(r); }
    });
  } else if(table.length){
    const r = table[0];
    db.head.forEach((h, i) => { const tr = t.insertRow(); const th = document.createElement('th'); th.textContent = h; const td = document.createElement('td'); td.textContent = r[i]; tr.appendChild(th); tr.appendChild(td); });
    t.classList.add('click'); t.onclick = () => openPopup(r);
  }
  const wrap = document.createElement('div'); wrap.className='tw'; wrap.appendChild(t); out.appendChild(wrap);
  // only vertical is clickable for popup
  if(view.value === 'v' && table.length){ t.onclick = () => openPopup(table[0]); }
}
function sortBy(i){
  if(sortCol === i) sortDir = -sortDir; else { sortCol = i; sortDir = 1; }
  const num = v => { const x = parseFloat(String(v).replace(/[^0-9.\-]/g, '')); return isNaN(x) ? null : x; };
  table.sort((a, b) => {
    const x = num(a[i]), y = num(b[i]);
    if(x !== null && y !== null) return (x - y) * sortDir;
    return String(a[i]).localeCompare(String(b[i]), undefined, {numeric:true}) * sortDir;
  });
  draw();
}
function selectRow(tr){ document.querySelectorAll('table.grid tr.sel').forEach(r => r.classList.remove('sel')); tr.classList.add('sel'); }
function openPopup(r){ currentRow = r;
  const g = $('popGrid'); g.replaceChildren();
  $('popTitle').textContent = r[0] + ' — all ' + db.head.length + ' columns';
  db.head.forEach((h, i) => { const c = document.createElement('div'); c.className = 'cell'; const l = document.createElement('div'); l.className='lbl'; l.textContent = h; const v = document.createElement('div'); v.className='val'; v.textContent = r[i] || '—'; c.appendChild(l); c.appendChild(v); g.appendChild(c); });
  $('popup').hidden = false; $('backdrop').hidden = false;
}
function closePopup(){ $('popup').hidden = true; $('backdrop').hidden = true; currentRow = null; }
let currentRow = null;

function doSearch(){
  const raw = q.value, key = norm(raw);
  page = 0; lastSearch = key;
  if(!(allBox.checked) && view.value === 'v'){}
  return key;
}
function showResult(key){
  const idx = keys.get(key);
  if(idx === undefined){
    table = [];
    stateEl.textContent = 'No record for \u201C' + rawClean(q.value) + '\u201D in ' + db.head[db.keyCol];
    stateEl.className = 'state miss';
    if(!allBox.checked){ pager.hidden = true; }
    draw();
    const tw = document.createElement('div'); tw.className='tw'; tw.textContent = 'Exact key only \u2014 try the key exactly as it appears in the CSV.'; // not appended; shown below
    return false;
  }
  stateEl.textContent = '1 match \u00B7 ' + db.head[db.keyCol] + ': ' + db.rows[idx][db.keyCol];
  stateEl.className = 'state hit';
  if(allBox.checked){
    // highlight in the table
    table = [db.rows[idx]];
    pager.hidden = true; draw();
  } else {
    table = [db.rows[idx]]; pager.hidden = true; draw();
  }
  return true;
}
const rawClean = s => String(s).replace(/\s+/g, ' ').trim();

function search(){
  if(allBox.checked){
    filterRows();
    return;
  }
  const key = norm(q.value);
  if(!key){ clearSearch(); return; }
  showResult(key);
}
function filterRows(){
  const key = norm(q.value);
  page = 0;
  if(!key){ stateEl.textContent = ''; stateEl.className='state'; }
  else {
    const n = filtered.length = db.rows.filter(r => db.head.some((h, i) => String(r[i]).toLowerCase().includes(key))).length;
    // assigned below
  }
  const term = key;
  filtered = term ? db.rows.filter(r => db.head.some((h, i) => String(r[i]).toLowerCase().includes(term))) : db.rows.slice();
  const exact = term ? keys.get(term) : -1;
  let base = filtered.slice();
  if(sortCol >= 0){
    const num = v => { const x = parseFloat(String(v).replace(/[^0-9.\-]/g, '')); return isNaN(x) ? null : x; };
    base.sort((a, b) => { const x = num(a[sortCol]), y = num(b[sortCol]); if(x !== null && y !== null) return (x - y) * sortDir; return String(a[sortCol]).localeCompare(String(b[sortCol]), undefined, {numeric:true}) * sortDir; });
  }
  table = base.slice(page * perPage, page * perPage + perPage);
  if(page * perPage >= base.length && base.length){ page = Math.max(0, Math.ceil(base.length / perPage) - 1); table = base.slice(page * perPage, page * perPage + perPage); }
  if(term){
    stateEl.className = 'state hit';
    stateEl.textContent = filtered.length + (filtered.length === 1 ? ' row' : ' rows') + ' match \u201C' + rawClean(term) + '\u201D' + (exact !== -1 ? ' \u00B7 exact key found' : ' \u00B7 no exact key');
  } else { stateEl.className = 'state'; stateEl.textContent = ''; }
  pager.hidden = false;
  const from = base.length ? page * perPage + 1 : 0, to = Math.min(base.length, page * perPage + perPage);
  pg.textContent = 'Rows ' + from + ' to ' + to + ' of ' + base.length;
  prev.disabled = page === 0; next.disabled = (page + 1) * perPage >= base.length;
  getFilteredBase = base;
  renderTableOnly();
}
let getFilteredBase = [];
function renderTableOnly(){
  out.replaceChildren();
  const t = document.createElement('table'); t.className = 'grid';
  const tr = t.insertRow();
  { const th = document.createElement('th'); th.textContent = '#'; th.className = 'rn'; tr.appendChild(th); }
  db.head.forEach((h, i) => {
    const th = document.createElement('th'); th.textContent = h; th.className = 'sort';
    const ar = document.createElement('span'); ar.className = 'ar'; ar.textContent = i === sortCol ? (sortDir > 0 ? '\u25B2' : '\u25BC') : '';
    th.appendChild(ar); th.onclick = () => { sortCol0(i); }; tr.appendChild(th);
  });
  const term = norm(q.value);
  table.forEach(r => {
    const tr = t.insertRow(); tr.classList.add('click');
    r.forEach((x, i) => {
      const td = tr.insertCell();
      if(term && String(x).toLowerCase().includes(term)){ const m = x.toLowerCase().indexOf(term); td.innerHTML = esc(String(x).slice(0,m)) + '<mark>' + esc(String(x).slice(m, m + term.length)) + '</mark>' + esc(String(x).slice(m + term.length)); }
      else td.textContent = x;
    });
    tr.onclick = () => { if(tr.dataset.dbl === '1'){ tr.dataset.dbl = '0'; return; } selectRow(tr); };
    tr.ondblclick = () => openPopup(r);
  });
  const wrap = document.createElement('div'); wrap.className = 'tw'; wrap.appendChild(t); out.appendChild(wrap);
}
function sortCol0(i){
  if(sortCol === i) sortDir = -sortDir; else { sortCol = i; sortDir = 1; }
  filterRows();
}
function startTable(){
  page = 0; sortCol = -1; sortDir = 1;
  filtered = db.rows.slice();
  stateEl.textContent = ''; stateEl.className = 'state';
  pager.hidden = false;
  pg.textContent = 'Rows 1 to ' + Math.min(perPage, filtered.length) + ' of ' + filtered.length;
  prev.disabled = true; next.disabled = filtered.length <= perPage;
  filterRows();
}
function clearSearch(){
  q.value = ''; table = []; page = 0; stateEl.textContent = 'Type a key and press Search, or tick \u201CView whole table\u201D to browse all records.'; stateEl.className = 'state';
  out.replaceChildren(); pager.hidden = true; if(allBox.checked){ filterRows(); } q.focus();
}

/* ---------- search events ---------- */
$('bSearch').onclick = search;
$('bClear').onclick = clearSearch;
q.addEventListener('keydown', e => { if(e.key === 'Enter') search(); if(e.key === 'Escape') clearSearch(); });
q.addEventListener('input', () => { if(allBox.checked) filterRows(); });
view.addEventListener('change', () => { if(table.length && !allBox.checked) draw(); save(); });
allBox.addEventListener('change', () => { if(allBox.checked) startTable(); else { table = []; out.replaceChildren(); pager.hidden = true; stateEl.textContent = 'Type a key and press Search.'; stateEl.className = 'state'; save(); } });
prev.onclick = () => { page--; filterRows(); };
next.onclick = () => { page++; filterRows(); };
$('popClose').onclick = closePopup; $('backdrop').onclick = closePopup;
document.addEventListener('keydown', e => { if(e.key === 'Escape'){ if(!$('popup').hidden) closePopup(); else if(openMenu) closeMenu(); } });

/* ---------- bottom pill ---------- */
function renderPill(){
  pillShort.textContent = db ? '(' + db.rows.length.toLocaleString() + ' records)' : '(no database)';
  if(db){
    pill.classList.remove('warn');
    pillFields.innerHTML = '<span><span class="lbl">Database</span><b>' + esc(db.bin) + '</b></span><span><span class="lbl">Source</span><b>' + esc(db.name + '.csv') + '</b></span><span><span class="lbl">Records</span><b>' + db.rows.length.toLocaleString() + '</b></span><span><span class="lbl">Created</span><b>' + esc(db.created) + '</b></span><span><span class="lbl">Size</span><b>' + db.size + ' MB</b></span>';
  } else {
    pill.classList.add('warn');
    pillFields.innerHTML = '<span><span class="lbl">Status</span><b>No database loaded</b></span>';
  }
}
pill.onclick = e => { e.stopPropagation(); pill.classList.toggle('open'); pill.classList.toggle('warn', !db); };
document.addEventListener('click', e => { if(!pill.contains(e.target)) pill.classList.remove('open'); });
renderPill();

/* ---------- top bar drag ---------- */
{ let mx = null; const mb = document.querySelector('.menubar');
  mb.addEventListener('pointerdown', e => { if(e.target.closest('button')) return; mx = { x: e.clientX, c: card.getBoundingClientRect(), s: stage.getBoundingClientRect() }; pos = pos || { x: mx.c.left - mx.s.left, y: mx.c.top - mx.s.top, w: mx.c.width }; mb.setPointerCapture(e.pointerId); });
  mb.addEventListener('pointermove', e => { if(!mx) return; pos.x = e.clientX - mx.s.left - (mx.x - (mx.c.left - mx.s.left)); pos.y = pos.y; clampCard(); });
  mb.addEventListener('pointerup', () => { mx = null; save(); });
}
/* ---------- menus ---------- */
const MENUS = {
  app: () => [
    ['About RowSeek', 'about'], null,
    ['Settings…', 'settings', '\u2318,'], ['Lock now', 'lock', '\u2318L'], null,
    ['Close window', 'closewin', '\u2318W']
  ],
  file: () => [
    ['Open database…', 'open', '\u2318O'], ['Import CSV…', 'import', '\u21E7\u2318O'], ['New CSV in Settings…', 'settings'], null,
    ['Settings…', 'settings', '\u2318,'], ['Lock now', 'lock', '\u2318L'], null, ['Destroy CSV…', 'destroycsv'], null, ['Close window', 'closewin', '\u2318W']
  ],
  edit: () => [
    ['Undo (in notes)', 'undo', '\u2318Z'], ['Redo (in notes)', 'redo', '\u21E7\u2318Z'], null,
    ['Cut', 'cut'], ['Copy', 'copy'], ['Paste', 'paste'], null, ['Select all', 'selall']
  ],
  view: () => [
    ['Horizontal', 'h', view.value === 'h' ? '\u2713' : ''], ['Vertical', 'v', view.value === 'v' ? '\u2713' : ''],
    ['View whole table', 'all', allBox.checked ? '\u2713' : ''], null,
    ['Zoom in', 'zin', '\u2318+'], ['Zoom out', 'zout', '\u2318\u2212'], ['Actual size', 'z0', '\u23180'], null,
    ['Wallpaper…', 'settings']
  ],
  window: () => [
    ['Minimise', 'min', '\u2318M'], ['Zoom', 'max'], ['Centre card', 'centre'], null,
    ['Windows controls (top right)', 'platwin', docEl.dataset.plat === 'win' ? '\u2713' : ''], ['macOS controls (top left)', 'platmac', docEl.dataset.plat === 'mac' ? '\u2713' : '']
  ],
  wall: () => [
    ['Show wallpaper', 'wshow', docEl.style.getPropertyValue('--wall') || docEl.style.getPropertyValue('--wall-colour') ? '\u2713' : ''],
    ['Remove wallpaper', 'wremove'], ['Colour wallpaper…', 'settings'], ['Choose image…', 'wimage'], null,
    ['Rotate wallpapers in folder', 'wrotate', wallRotating ? '\u2713' : ''], ['Change every…', 'settings']
  ],
  notes: () => [ ['Open notepad', 'notes', '\u2318N'], ['New note', 'notenew'], ['Save note', 'notesave', '\u2318S'] ],
  help: () => [
    ['How search works', 'hsearch'], ['How the database is built', 'hbuild'], ['Using the notes panel', 'hnotes'], ['Big CSV files', 'hbig'], ['Keyboard shortcuts', 'hkeys'], null, ['About RowSeek', 'about']
  ]
};
const ACTIONS = {
  about: () => alert('RowSeek 1.0 (mockup)\nYour CSV, searchable offline. A database stays on your computer.\n\nRecords are read-only in the real app: it never deletes or changes the CSV.'),
  lock: () => lockNow(),
  closewin: () => lockNow(),
  open: () => $('csvFile').click(),
  import: () => $('csvFile').click(),
  settings: () => openPanel(settings),
  notes: () => openPanel(notesEl),
  notenew: () => { const name = 'Note ' + (Object.keys(notes).length + 1); notes[name] = '<p></p>'; activeNote = name; loadNote(); save(); ed.focus(); },
  notesave: () => saveNote(),
  destroycsv: () => { showModal('Destroy the CSV?', 'The database is ready. Your original CSV is no longer needed, but RowSeek has not deleted it. Destroying it here is permanent.', [['Keep it','keep'],['Destroy CSV','doDestroy']]); },
  undo: () => { if(document.activeElement === ed) document.execCommand('undo'); },
  redo: () => { if(document.activeElement === ed) document.execCommand('redo'); },
  cut: () => document.execCommand('cut'), copy: () => document.execCommand('copy'), paste: () => {}, selall: () => { if(document.activeElement === ed) document.execCommand('selectAll'); },
  h: () => { view.value = 'h'; if(table.length && !allBox.checked) draw(); save(); },
  v: () => { view.value = 'v'; if(table.length && !allBox.checked) draw(); save(); },
  all: () => { allBox.checked = !allBox.checked; allBox.dispatchEvent(new Event('change')); },
  zin: () => setZoom(+1), zout: () => setZoom(-1), z0: () => setZoom(0),
  min: () => toggleMin(), max: () => toggleMax(), centre: () => { pos = null; applyPos(); save(); },
  platwin: () => { docEl.dataset.plat = 'win'; save(); }, platmac: () => { docEl.dataset.plat = 'mac'; save(); },
  wshow: () => { if(!docEl.style.getPropertyValue('--wall') && !docEl.style.getPropertyValue('--wall-colour')) setWall(WALLPAPER, ''); },
  wremove: () => setWall('', ''),
  wimage: () => $('wFile').click(),
  wrotate: () => { $('wRotate').checked = !$('wRotate').checked; $('wRotate').dispatchEvent(new Event('change')); },
  hsearch: () => alert('How search works\n\nRowSeek looks up your search box value as an exact key in the column you chose when you built the database. Capitals and extra spaces are ignored: "TWR", "twr" and " TWR " all match.\n\nIt is not a partial match: "tw" will not find "TWR". To find part of a value, tick View whole table and type in the search box — that filters every column as you type.\n\nIn the real app the lookup is a perfect-hash index, so it answers in the same time whether the database has 53 records or 43 million.'),
  hbuild: () => alert('How the database is built\n\nWhen you import a CSV, RowSeek reads it once and writes a .bin file next to nothing else — the database. The search column you choose must have a different value in every row.\n\nAfter the build you can delete the CSV if you like: the .bin is self-contained. Nothing is sent anywhere; it all happens on your computer.'),
  hnotes: () => alert('Using the notes panel\n\nOpen notes from the Notes menu or \u2318N. It is a small editor: bold, italic, underline, text size, bullet and numbered lists.\n\nNew starts an empty note. Save stores the current note under its name. The text is kept in this browser only.'),
  hbig: () => alert('Big CSV files\n\nExcel loads the whole file into memory, which is why a 1 GB CSV makes it stumble. RowSeek (the real app) streams the CSV into an on-disk index, then jumps straight to the record you asked for, so search uses almost no memory.\n\nThe mockup you are looking at holds about 50 sample rows in the browser and cannot prove 5 GB — the real Python app passed a 5 GB, 43-million-row CSV.'),
  hkeys: () => alert('Keyboard shortcuts\n\n\u2318K focus search  \u2318L lock  \u2318N notes  \u2318, settings  \u2318O open  \u21E7\u2318O import  \u2318W close\nEsc clear search / close popup  \u2318+ / \u2318\u2212 zoom'),
};
let openMenu = null, openMenuBtn = null;
function closeMenu(){ if(openMenu) openMenu.remove(); if(openMenuBtn) openMenuBtn.classList.remove('open'); openMenu = null; openMenuBtn = null; }
function showMenu(name, btn){
  closeMenu(); const items = MENUS[name](); const m = document.createElement('div'); m.className = 'menu';
  const r = btn.getBoundingClientRect(); m.style.left = Math.max(4, Math.min(r.left, innerWidth - 250)) + 'px'; m.style.top = '40px';
  items.forEach(it => {
    if(!it){ m.appendChild(document.createElement('hr')); return; }
    const [label, act, key] = it; const b = document.createElement('button'); b.type='button';
    b.innerHTML = '<span>' + esc(label) + '</span>' + (key ? '<span class="k">' + esc(key) + '</span>' : '');
    b.onclick = e => { e.stopPropagation(); closeMenu(); ACTIONS[act] && ACTIONS[act](); };
    m.appendChild(b);
  });
  document.body.appendChild(m); m.onclick = e => e.stopPropagation();
  openMenu = m; openMenuBtn = btn; btn.classList.add('open');
}
document.querySelectorAll('.mb-item').forEach(b => b.onclick = e => { e.stopPropagation(); if(openMenuBtn === b) closeMenu(); else showMenu(b.dataset.menu, b); });
document.addEventListener('click', closeMenu);

/* ---------- panels ---------- */
function openPanel(p){
  const isNotes = p === notesEl;
  settings.classList.toggle('open', p === settings && !settings.classList.contains('open'));
  notesEl.classList.toggle('open', isNotes && !notesEl.classList.contains('open'));
  if(p === settings && settings.classList.contains('open')) notesEl.classList.remove('open');
  if(isNotes && notesEl.classList.contains('open')) settings.classList.remove('open');
}
document.querySelectorAll('[data-close]').forEach(b => b.onclick = (e) => { e.stopPropagation(); const p = $(b.dataset.close); p.classList.remove('open'); p.classList.remove('hover'); });
$('bSearch').addEventListener('pointerdown', e => e.preventDefault());

/* ---------- search card drag ---------- */
let drag = null;
grip.addEventListener('pointerdown', e => {
  const s = stage.getBoundingClientRect(), c = card.getBoundingClientRect();
  pos = pos || { x: c.left - s.left, y: c.top - s.top, w: c.width };
  drag = { dx: e.clientX - c.left, dy: e.clientY - c.top }; grip.setPointerCapture(e.pointerId); e.preventDefault();
});
grip.addEventListener('pointermove', e => { if(!drag) return; const s = stage.getBoundingClientRect(); pos.x = e.clientX - s.left - drag.dx; pos.y = e.clientY - s.top - drag.dy; clampCard(); });
grip.addEventListener('pointerup', () => { drag = null; save(); });
let rz = null;
let rzL = null;
$('resizeL').addEventListener('pointerdown', e => { const c = card.getBoundingClientRect(); pos = pos || { x: c.left - stage.getBoundingClientRect().left, y: c.top - stage.getBoundingClientRect().top, w: c.width }; rzL = { w: c.width, x: e.clientX, left: pos.x }; $('resizeL').setPointerCapture(e.pointerId); e.preventDefault(); e.stopPropagation(); });
$('resizeL').addEventListener('pointermove', e => { if(!rzL) return; const w = Math.max(380, Math.min(rzL.w - (e.clientX - rzL.x), innerWidth - 40)); pos.x = rzL.left + (rzL.w - w); pos.w = w; applyPos(); clampCard(); });
$('resizeL').addEventListener('pointerup', () => { rzL = null; clampCard(); save(); });
$('resize').addEventListener('pointerdown', e => { const c = card.getBoundingClientRect(); pos = pos || { x: c.left - stage.getBoundingClientRect().left, y: c.top - stage.getBoundingClientRect().top, w: c.width }; rz = { w: c.width, x: e.clientX }; $('resize').setPointerCapture(e.pointerId); e.preventDefault(); e.stopPropagation(); });
$('resize').addEventListener('pointermove', e => { if(!rz) return; if(!pos) pos = { x: 0, y: 0, w: rz.w }; pos.w = Math.max(380, Math.min(rz.w + e.clientX - rz.x, innerWidth - 40)); applyPos(); });
$('resize').addEventListener('pointerup', () => { rz = null; clampCard(); save(); });
window.addEventListener('resize', () => { if(pos) clampCard(); });

/* ---------- notes hover tab (right edge) ---------- */
const notesPanel = document.querySelector('.panel.right'), hz = $('hoverzone'), ntab = $('notetab');
function showNotes(){ notesPanel.classList.add('open'); }
function hideNotes(){ if(!notesPanel.dataset.pinned) notesPanel.classList.remove('open'); }
hz.addEventListener('mouseenter', showNotes);
ntab.addEventListener('mouseenter', showNotes); ntab.addEventListener('click', showNotes);
notesPanel.addEventListener('mouseenter', showNotes);
notesPanel.addEventListener('mouseleave', () => { if(!notesPanel.dataset.pinned) hideNotes(); });
document.addEventListener('pointerdown', e => { if(!notesPanel.contains(e.target) && e.target !== ntab && !e.target.closest('.menu') && !e.target.closest('#hoverzone')) hideNotes(); });

/* ---------- business name live + title controls ---------- */
biz.addEventListener('input', () => { $('sName').value = biz.textContent; save(); });
$('bizSize').addEventListener('change', e => { biz.style.fontSize = e.target.value + 'px'; save(); });
$('bizColour').addEventListener('input', e => { biz.style.color = e.target.value; save(); });
$('bizReset').onclick = () => { biz.style.fontSize = ''; biz.style.color = ''; $('bizSize').value = '34'; save(); };
document.querySelectorAll('#barShape button').forEach(b => b.onclick = () => { docEl.dataset.bar = b.dataset.s; document.querySelectorAll('#barShape button').forEach(x => x.classList.toggle('on', x === b)); save(); });

/* ---------- modal helper ---------- */
function showModal(title, text, buttons){
  const m = $('modal'); $('mTitle').textContent = title; $('mText').textContent = text;
  const acts = $('mActs'); acts.replaceChildren();
  buttons.forEach(([label, id, primary]) => { const b = document.createElement('button'); b.className = 'btn' + (primary ? ' primary' : ''); b.textContent = label; b.onclick = () => { m.hidden = true; MODAL[id] && MODAL[id](); }; acts.appendChild(b); });
  m.hidden = false;
}
const MODAL = {
  keep: () => toast('CSV kept. File \u25B8 Destroy CSV if you change your mind.'),
  doDestroy: () => { csvDestroyed = true; toast('CSV destroyed (mockup \u2014 the real app deletes the file)'); }
};
let csvDestroyed = false;
/* ---------- row popup actions ---------- */
function rowText(r){ return db.head.map((h, i) => h + ': ' + r[i]).join('\n'); }
$('popCopy').onclick = async () => { if(!currentRow) return; try { await navigator.clipboard.writeText(rowText(currentRow)); toast('Row copied to clipboard'); } catch(e) { toast('Could not copy'); } };
$('popPrint').onclick = () => { if(!currentRow) return; toast('Print dialog would open (mockup)'); };
$('popNote').onclick = () => { if(!currentRow) return; const name = 'Note ' + (Object.keys(notes).length + 1); notes[name] = '<p>' + db.head[0] + ': ' + String(currentRow[0] || '').replace(/</g,'&lt;') + '</p>'; activeNote = name; loadNote(); save(); openPanel(notesEl); };

/* ---------- delete row (mockup: removes from loaded rows and refreshes index) ---------- */
$('popDelete').onclick = () => { if(!currentRow) return; const idx = db.rows.indexOf(currentRow); if(idx >= 0) db.rows.splice(idx, 1); closePopup(); buildIndex(db.rows, db.keyCol); renderPill(); if(allBox.checked) filterRows(); else { table = []; out.replaceChildren(); } toast('Row removed from this view'); };
$('popClose2').onclick = closePopup;

/* ---------- business name live ---------- */
$('sName').addEventListener('input', () => { biz.textContent = $('sName').value.trim() || 'My Business Name'; save(); });

/* ---------- schemes + bar colours ---------- */
const SCHEMES = [['light','Light',['#ffffff','#2563eb','#e9edf3']],['dark','Dark',['#141922','#3b82f6','#0c0f14']],['contrast','High contrast',['#000000','#ffe600','#ffffff']],['sepia','Sepia',['#fbf6ea','#9a5b13','#efe6d4']],['ocean','Ocean',['#0f3648','#22c1dc','#0b2a3a']]];
const sw = $('schemes');
SCHEMES.forEach(([id, name, cols]) => { const b = document.createElement('button'); b.className = 'sw' + (docEl.dataset.scheme === id ? ' on' : ''); b.title = name; b.setAttribute('aria-label', name + ' scheme'); b.innerHTML = cols.map(c => '<i style="background:' + c + '"></i>').join(''); b.onclick = () => { docEl.dataset.scheme = id; document.querySelectorAll('#schemes .sw').forEach(x => x.classList.remove('on')); b.classList.add('on'); save(); }; sw.appendChild(b); });
const BARS = ['', '#ffffff', '#f1f5f9', '#dbeafe', '#fef3c7', '#dcfce7', '#111827', '#2563eb'];
const bc = $('barColours');
BARS.forEach(c => { const b = document.createElement('button'); b.className = 'sw' + ((docEl.style.getPropertyValue('--search-bg') || '') === c ? ' on' : ''); b.title = c || 'Theme default'; b.style.background = c || 'repeating-linear-gradient(45deg,#ccc 0 6px,#fff 6px 12px)'; b.onclick = () => { if(c){ docEl.style.setProperty('--search-bg', c); docEl.style.setProperty('--search-btn', c); docEl.style.setProperty('--search-btn-ink', isDark(c) ? '#fff' : '#111'); if(isDark(c)){ docEl.style.setProperty('--search-border', '#fff'); } else docEl.style.removeProperty('--search-border'); } else { docEl.style.removeProperty('--search-bg'); docEl.style.removeProperty('--search-btn'); docEl.style.removeProperty('--search-btn-ink'); } document.querySelectorAll('#barColours .sw').forEach(x => x.classList.remove('on')); b.classList.add('on'); save(); }; bc.appendChild(b); });
function isDark(hex){ const c = hex.replace('#',''); const r = parseInt(c.slice(0,2),16), g = parseInt(c.slice(2,4),16), b = parseInt(c.slice(4,6),16); return (r*299 + g*587 + b*114) / 1000 < 140; }
$('barCustom').addEventListener('input', e => { const c = e.target.value; docEl.style.setProperty('--search-bg', c); docEl.style.setProperty('--search-btn', c); docEl.style.setProperty('--search-btn-ink', isDark(c) ? '#fff' : '#111'); document.querySelectorAll('#barColours .sw').forEach(x => x.classList.remove('on')); save(); });
$('barReset').onclick = () => { docEl.style.removeProperty('--search-bg'); docEl.style.removeProperty('--search-btn'); docEl.style.removeProperty('--search-btn-ink'); save(); };

/* ---------- wallpaper: image, colours, gradients, folder cycle ---------- */
const WALLCOLS = [['','Plain'],['#2563eb','Blue'],['#0f766e','Teal'],['#7c3aed','Violet'],['#b45309','Amber'],['#1f2937','Slate'],['linear-gradient(135deg,#1e3a8a,#7c3aed)','Indigo'],['linear-gradient(135deg,#0f766e,#2563eb)','Sea']];
const wc = $('wallColours');
WALLCOLS.forEach(([c, name]) => { const b = document.createElement('button'); b.className = 'sw'; b.title = name; b.setAttribute('aria-label', name + ' wallpaper'); b.style.background = c ? (c.startsWith('linear') ? c : c) : 'repeating-linear-gradient(45deg,#ccc 0 6px,#fff 6px 12px)'; b.onclick = () => { setWall('', c || ''); save(); }; wc.appendChild(b); });
function setWall(image, colour){
  docEl.style.removeProperty('--wall');
  docEl.style.removeProperty('--wall-colour');
  if(image){ stage.style.backgroundImage = 'url("' + image + '")'; stage.style.backgroundColor = ''; docEl.dataset.wallmode = 'image'; docEl.style.setProperty('--wall', image === WALLPAPER ? 'DEFAULT' : image); stage.classList.toggle('no-wall', image === WALLPAPER ? false : false); stage.style.display=''; }
  else if(colour){ docEl.style.setProperty('--wall-colour', colour); stage.classList.toggle('no-wall', colour === ''); if(colour) { if(colour.startsWith('linear')){ stage.style.backgroundImage = colour; stage.style.backgroundColor = ''; } else { stage.style.backgroundImage = ''; stage.style.backgroundColor = colour; } } }
  else { stage.style.backgroundImage = ''; stage.style.backgroundColor = ''; stage.classList.add('no-wall'); docEl.dataset.wallmode = 'plain'; }
  if(image || colour) stage.classList.remove('no-wall');
}
function currentBackground(){ const c = docEl.style.getPropertyValue('--wall-colour'); if(c) return c; return docEl.style.getPropertyValue('--wall') ? 'image' : ''; }
if(saved.wallColour) setWall('', saved.wallColour);
else if(saved.wall === undefined) setWall(WALLPAPER, '');

let wallFiles = [], wallIdx = 0, wallRotating = false, wallTimer = null;
function nextWall(){ if(!wallFiles.length) return; wallIdx = (wallIdx + 1) % wallFiles.length; const url = URL.createObjectURL(wallFiles[wallIdx]); setWall(url, ''); }
function scheduleRotate(){
  clearInterval(wallTimer);
  wallRotating = $('wRotate').checked && wallFiles.length > 1;
  if(wallRotating) wallTimer = setInterval(nextWall, (+$('wEvery').value || 10) * 60 * 1000);
}
$('wRotate').onchange = () => { if($('wRotate').checked && wallFiles.length < 2){ $('wRotate').checked = false; toast('Choose a folder with 1 or more images first'); } scheduleRotate(); };
$('wEvery').onchange = scheduleRotate;
$('wChoose').onclick = () => $('wFile').click();
$('wFile').onchange = e => { const f = e.target.files[0]; if(!f) return; if(f.size > 20e6){ toast('That image is over 20 MB'); return; } const url = URL.createObjectURL(f); setWall(url, ''); save(); };
$('wRemove').onclick = () => { setWall('', ''); save(); };
$('wFolder').onclick = () => $('wDir').click();
$('wDir').onchange = e => { wallFiles = [...e.target.files].filter(f => /^image\//.test(f.type) || /\.(jpe?g|png|webp|gif|bmp)$/i.test(f.name)); wallIdx = 0; $('wFolderName').textContent = wallFiles.length ? wallFiles.length + ' image' + (wallFiles.length === 1 ? '' : 's') + ' in folder' : 'no images in folder'; $('wRotate').checked = wallFiles.length > 1; scheduleRotate(); if(wallFiles.length) nextWall(); };

/* ---------- CSV import ---------- */
let pendingCSV = null;
$('csvChoose').onclick = () => $('csvFile').click();
$('csvFile').onchange = e => {
  const f = e.target.files[0]; if(!f) return; pendingCSV = f; $('csvName').textContent = f.name;
  const rd = new FileReader();
  rd.onload = () => { const head = rd.result.split(/\r?\n/)[0]; const cols = parseCSVLine(head); if(cols.length < 2){ $('csvHint').textContent = 'That does not look like a CSV (no columns found).'; return; } $('colSel').replaceChildren(...cols.map((c, i) => { const o = document.createElement('option'); o.value = String(i); o.textContent = c || 'Column ' + (i + 1); return o; })); $('colRow').hidden = false; $('csvHint').textContent = 'Choose the column to search by. Every value in it must be different.'; };
  rd.onerror = () => { $('csvHint').textContent = 'Could not read that file.'; };
  rd.readAsText(f.slice(0, 65536));
};
function parseCSVLine(t){
  const out = []; let f = '', q = false;
  for(let i = 0; i < t.length; i++){ const c = t[i];
    if(q){ if(c === '"'){ if(t[i+1] === '"'){ f += '"'; i++; } else q = false; } else f += c; }
    else if(c === '"') q = true; else if(c === ','){ out.push(f); f = ''; } else f += c; }
  out.push(f); return out;
}
function parseCSV(text){
  const rows = []; let r = [], f = '', q = false;
  for(let i = 0; i < text.length; i++){ const c = text[i];
    if(q){ if(c === '"'){ if(text[i+1] === '"'){ f += '"'; i++; } else q = false; } else f += c; }
    else if(c === '"') q = true; else if(c === ','){ r.push(f); f = ''; }
    else if(c === '\n' || c === '\r'){ if(c === '\r' && text[i+1] === '\n') i++; r.push(f); f = ''; if(r.some(x => x !== '')) rows.push(r); r = []; }
    else f += c; }
  if(f !== '' || r.length){ r.push(f); if(r.some(x => x !== '')) rows.push(r); }
  return rows;
}
$('build').onclick = () => {
  if(!pendingCSV){ toast('Choose a CSV first'); return; }
  const col = +$('colSel').value; const bar = $('prog').querySelector('i'); $('prog').hidden = false; bar.style.width = '10%';
  const rd = new FileReader();
  rd.onload = () => {
    bar.style.width = '45%';
    const rows = parseCSV(rd.result); const head = rows.shift() || [];
    if(!rows.length){ $('csvHint').textContent = 'The CSV has no data rows.'; $('prog').hidden = true; return; }
    const seen = new Set(); let dup = -1;
    rows.forEach((r, i) => { const k = norm(r[col] || ''); if(seen.has(k)) dup = i; seen.add(k); });
    bar.style.width = '100%';
    if(dup !== -1){ $('csvHint').textContent = 'Column \u201C' + head[col] + '\u201D has a duplicate value (row ' + (dup + 2) + '). Pick a column where every value is different.'; }
    else {
      db = { name: pendingCSV.name.replace(/\.csv$/i, ''), bin: pendingCSV.name.replace(/\.csv$/i, '.bin'), head, rows, keyCol: col, created: new Date().toLocaleString('en-NZ', {day:'2-digit', month:'2-digit', year:'numeric', hour:'2-digit', minute:'2-digit'}).replace(',', ''), size: +(pendingCSV.size / 1e6).toFixed(2) };
      buildIndex(rows, col); renderPill(); $('csvHint').textContent = 'Database ready: ' + rows.length + ' records. You can now remove the CSV.'; showModal('Keep the CSV?', 'The database is built and the CSV is not needed any more. Keep it, or destroy it now \u2014 you can also do it later from File \u25B8 Destroy CSV.', [['Keep CSV','keep'],['Destroy CSV','doDestroy',1]]);
      $('colRow').hidden = true; $('prog').hidden = true; pendingCSV = null; $('csvName').textContent = 'none chosen';
      clearSearch();
    }
    setTimeout(() => { $('prog').hidden = true; }, 400);
  };
  rd.readAsText(pendingCSV);
};

/* ---------- notes editor ---------- */
let notes = saved.notes || { 'Untitled note': '<p>Notes for the desk…</p>' };
let activeNote = saved.active || 'Untitled note';
function loadNote(){ ed.innerHTML = notes[activeNote] || ''; $('edName').textContent = activeNote; }
function saveNote(){ const name = (edDetailsName(ed.innerText) || activeNote).slice(0, 40); notes[name] = ed.innerHTML; activeNote = name; $('edName').textContent = name; save(); toast('Note saved'); }
function edDetailsName(t){ return ''; }
document.querySelectorAll('#edTools .tb[data-cmd]').forEach(b => b.onclick = () => { ed.focus(); document.execCommand(b.dataset.cmd, false, null); b.classList.toggle('on'); });
$('edSize').onchange = e => { ed.focus(); document.execCommand('fontSize', false, e.target.value); };
ed.addEventListener('input', () => { notes[activeNote] = ed.innerHTML; save(); });
$('edNew').onclick = () => { const name = 'Note ' + (Object.keys(notes).length + 1); notes[name] = '<p></p>'; activeNote = name; loadNote(); save(); ed.focus(); };
$('edSave').onclick = saveNote;
ed.addEventListener('keydown', e => { if(e.key === 'Tab'){ e.preventDefault(); document.execCommand('insertText', false, '    '); } });
loadNote();

/* ---------- settings name live done above; auto-lock ---------- */
autoLock.onchange = save;
$('bLockNow').onclick = () => lockNow();
let idleTimer = null;
function resetIdle(){ clearTimeout(idleTimer); if(autoLock.checked && $('lock').hidden) idleTimer = setTimeout(lockNow, 10 * 60 * 1000); }
['pointerdown','keydown','input','wheel'].forEach(ev => document.addEventListener(ev, resetIdle, true));
resetIdle();
function lockNow(){ $('lock').hidden = false; $('lockPw').value = ''; $('lockErr').textContent = ''; setTimeout(() => $('lockPw').focus(), 30); }
$('lockForm').onsubmit = e => { e.preventDefault(); const pw = $('lockPw').value; if(pw === 'keyvault'){ $('lock').hidden = true; resetIdle(); } else { $('lockErr').textContent = 'Wrong password. (Demo: keyvault)'; $('lockPw').select(); } };

/* ---------- window controls ---------- */
let minimised = false, zm = 1;
$('wMin').onclick = toggleMin; $('wMax').onclick = toggleMax; $('wClose').onclick = lockNow;
function toggleMin(){
  if(minimised){ docEl.style.zoom = ''; stage.style.opacity = ''; minimised = false; document.body.style.background = ''; return; }
  minimised = true; stage.style.opacity = '0'; stage.style.pointerEvents = 'none';
  toast('Minimised — click anywhere to bring the window back'); document.body.style.background = 'repeating-linear-gradient(45deg, #8a8f99 0 14px, #7d828c 14px 28px)';
  const back = () => { toggleMin(); document.removeEventListener('pointerdown', back, true); };
  setTimeout(() => document.addEventListener('pointerdown', back, true), 60);
}
function toggleMax(){ if(!minimised) toggleMin(); }
function setZoom(d){ if(!zm) zm = 1; zm = d === 0 ? 1 : Math.max(.6, Math.min(2, zm + d * .1)); document.body.style.zoom = zm.toFixed(2); }

/* ---------- keyboard ---------- */
document.addEventListener('keydown', e => {
  if(e.metaKey || e.ctrlKey){
    const k = e.key.toLowerCase();
    if(k === 'l'){ e.preventDefault(); lockNow(); }
    else if(k === 'n'){ e.preventDefault(); openPanel(notesEl); }
    else if(k === 'o'){ e.preventDefault(); pickCSV(); }
    else if(k === 'w'){ e.preventDefault(); lockNow(); }
    else if(k === 's'){ e.preventDefault(); saveNote(); }
    else if(k === '=' || k === '+'){ e.preventDefault(); setZoom(+1); }
    else if(k === '-'){ e.preventDefault(); setZoom(-1); }
    else if(k === '0'){ e.preventDefault(); setZoom(0); }
    else if(k === ','){ e.preventDefault(); openPanel(settings); }
  } else if(e.key === 'Escape' && !minimised){ if(!$('popup').hidden) closePopup(); else if(ed && Math.random() < -1){} }
});


/* ===================== v15 fixes ===================== */
const AUTHKEY = 'rowseek.auth';
function getAuth(){ return (window.__STATE__ && window.__STATE__.auth) || null; }
function setAuth(a){ window.__STATE__.auth = a; persistState({auth:a}); }
async function hashPw(s){ try{ const b = await crypto.subtle.digest('SHA-256', new TextEncoder().encode('rowseek:' + s)); return Array.from(new Uint8Array(b)).map(x => x.toString(16).padStart(2,'0')).join(''); }catch(e){ return 'plain:' + s; } }
async function checkPw(pw){ const a = getAuth(); if(!a) return pw === 'keyvault'; return (await hashPw(pw)) === a.h; }

/* ---- settings sections: one topic per menu item ---- */
const secs = {}; const SECKEY = {'Business name':'general','Appearance':'look','Wallpaper':'wall','New CSV':'csv','Lock':'lock'};
settings.querySelectorAll('.sec').forEach(s => { secs[SECKEY[s.querySelector('h3').textContent.trim()]] = s; });
const SECTITLE = {general:'Business name', look:'Colours & search bar', wall:'Wallpaper', csv:'New CSV database', lock:'Password & lock'};
function showSec(k){ Object.entries(secs).forEach(([n, s]) => s.hidden = (n !== k)); settings.dataset.sec = k; settings.querySelector('.panel-head').firstChild.textContent = SECTITLE[k] + ' '; settings.querySelector('.panel-body').scrollTop = 0; }
let noHover = 0;
function closeNotes(){ notesEl.classList.remove('open'); delete notesEl.dataset.pinned; noHover = Date.now() + 700; }
function pinNotes(){ settings.classList.remove('open'); notesEl.dataset.pinned = '1'; notesEl.classList.add('open'); }
function openPanel(p, sec){
  if(p === settings){
    const k = sec || 'general', same = settings.classList.contains('open') && settings.dataset.sec === k;
    notesEl.classList.remove('open'); delete notesEl.dataset.pinned;
    if(same){ settings.classList.remove('open'); return; }
    showSec(k); settings.classList.add('open');
  } else {
    if(notesEl.classList.contains('open') && notesEl.dataset.pinned){ closeNotes(); return; }
    pinNotes();
  }
}
function showNotes(){ if(Date.now() < noHover) return; notesEl.classList.add('open'); }
function hideNotes(){ if(!notesEl.dataset.pinned) notesEl.classList.remove('open'); }
ntab.addEventListener('click', pinNotes);
document.querySelectorAll('[data-close]').forEach(b => b.onclick = e => { e.stopPropagation(); if(b.dataset.close === 'notes') closeNotes(); else settings.classList.remove('open'); });
document.addEventListener('keydown', e => { if(e.key === 'Escape' && $('popup').hidden){ settings.classList.remove('open'); if(notesEl.classList.contains('open')) closeNotes(); } });
$('csvFile').addEventListener('change', () => { notesEl.classList.remove('open'); showSec('csv'); settings.classList.add('open'); });

/* ---- menus ---- */
Object.assign(MENUS, {
  app: () => [['About RowSeek','about'], null, ['Business name…','setgeneral'], ['Password & lock…','setlock'], ['Lock now','lock','\u2318L'], null, ['Close window','closewin','\u2318W']],
  file: () => [['Open database…','open','\u2318O'], ['New CSV database…','setcsv','\u21E7\u2318O'], null, ['Business name…','setgeneral','\u2318,'], ['Password & lock…','setlock'], ['Lock now','lock','\u2318L'], null, ['Destroy CSV…','destroycsv'], null, ['Close window','closewin','\u2318W']],
  view: () => [['Horizontal','h', view.value === 'h' ? '\u2713' : ''], ['Vertical','v', view.value === 'v' ? '\u2713' : ''], ['View whole table','all', allBox.checked ? '\u2713' : ''], null,
    ['Zoom in','zin','\u2318+'], ['Zoom out','zout','\u2318\u2212'], ['Actual size','z0','\u23180'], null, ['Colours & search bar…','setlook']],
  wall: () => [['Show wallpaper','wshow', docEl.style.getPropertyValue('--wall') || docEl.style.getPropertyValue('--wall-colour') ? '\u2713' : ''], ['Remove wallpaper','wremove'], null,
    ['Wallpaper settings…','setwall'], ['Choose image…','wimage'], ['Rotate wallpapers in folder','wrotate', wallRotating ? '\u2713' : '']]
});
Object.assign(ACTIONS, {
  settings: () => openPanel(settings, 'general'), setgeneral: () => openPanel(settings, 'general'), setlook: () => openPanel(settings, 'look'),
  setwall: () => openPanel(settings, 'wall'), setcsv: () => openPanel(settings, 'csv'), setlock: () => openPanel(settings, 'lock'),
  open: () => { notesEl.classList.remove('open'); showSec('csv'); settings.classList.add('open'); $('csvFile').click(); },
  import: () => ACTIONS.open()
});

/* ---- lock screen: wallpaper stays, hint, forgot password ---- */
$('lockErr').insertAdjacentHTML('beforebegin', '<div style="margin:6px 0"><button type="button" class="link" id="lockHint">Show hint</button> &middot; <button type="button" class="link" id="lockForgot">Forgot password?</button></div><div class="hint" id="lockHintText" style="min-height:18px"></div>');
function lockNow(){ stage.classList.add('locked'); $('lock').hidden = false; $('lockPw').value = ''; $('lockErr').textContent = ''; $('lockHintText').textContent = ''; setTimeout(() => $('lockPw').focus(), 30); }
function unlockNow(){ $('lock').hidden = true; stage.classList.remove('locked'); resetIdle(); }
$('lockHint').onclick = () => { const a = getAuth(); $('lockHintText').textContent = a ? (a.hint ? 'Hint: ' + a.hint : 'No hint was set.') : 'Hint: demo password is keyvault'; };
$('lockForgot').onclick = () => showModal('Forgot the password?', 'There is no back door, on purpose. The only way back in is to reset RowSeek: this deletes the database, notes and password from this computer. Your original CSV is never touched, so you can build a fresh database from it afterwards.', [['Cancel','cancel'], ['Reset RowSeek…','forgot2']]);
Object.assign(MODAL, {
  cancel: () => {},
  forgot2: () => showModal('Really reset everything?', 'The database, notes and password on this computer will be erased. This cannot be undone.', [['Cancel','cancel'], ['Yes, erase and start fresh','doReset', true]]),
  doReset: () => { try{ localStorage.removeItem(KEY); localStorage.removeItem(AUTHKEY); }catch(e){} location.reload(); }
});
$('lockForm').onsubmit = async e => { e.preventDefault(); if(await checkPw($('lockPw').value)) unlockNow(); else { $('lockErr').textContent = 'Wrong password. Try the hint, or use Forgot password.'; $('lockPw').select(); } };

/* ---- password + hint setup (Settings > Password & lock) ---- */
secs.lock.querySelector('h3').textContent = 'Password & lock';
secs.lock.querySelector('p.hint').innerHTML = 'Until you choose a password the demo password is <b>keyvault</b>. The hint is shown on the lock screen to anyone, so never put the password in it.';
secs.lock.insertAdjacentHTML('beforeend', '<div class="row"><input class="f" id="pwOld" type="password" placeholder="Current password"></div><div class="row"><input class="f" id="pwNew" type="password" placeholder="New password (4+ characters)"></div><div class="row"><input class="f" id="pwHint" placeholder="Hint, e.g. first pet + year" maxlength="80"><button class="sb p" id="pwSave">Save</button></div>');
$('pwSave').onclick = async () => {
  if(!(await checkPw($('pwOld').value))){ toast('Current password is wrong'); return; }
  const nw = $('pwNew').value, hint = $('pwHint').value.trim();
  if(nw.length < 4){ toast('Use at least 4 characters'); return; }
  if(hint && hint.toLowerCase().includes(nw.toLowerCase())){ toast('The hint must not contain the password'); return; }
  setAuth({h: await hashPw(nw), hint}); $('pwOld').value = $('pwNew').value = ''; toast('Password and hint saved');
};

/* ---- notes: visible list, title, safe names ---- */
function newNoteName(){ let i = Object.keys(notes).length + 1; while(notes['Note ' + i] !== undefined) i++; return 'Note ' + i; }
function renderNoteList(){ const l = $('edList'); l.replaceChildren(...Object.keys(notes).map(n => { const o = document.createElement('option'); o.value = n; o.textContent = n; o.selected = (n === activeNote); return o; })); }
function loadNote(){ ed.innerHTML = notes[activeNote] || ''; $('edTitle').value = activeNote; renderNoteList(); const n = Object.keys(notes).length; $('edName').textContent = n + (n === 1 ? ' note' : ' notes') + ' kept on this computer'; }
function saveNote(){
  const t = ($('edTitle').value.trim() || activeNote).slice(0, 40);
  if(t !== activeNote){ if(notes[t] !== undefined){ toast('A note called \u201C' + t + '\u201D already exists'); return; } delete notes[activeNote]; }
  notes[t] = ed.innerHTML; activeNote = t; save(); loadNote(); toast('Saved \u201C' + t + '\u201D \u2014 find all notes in the list at the top');
}
$('edNew').onclick = ACTIONS.notenew = () => { const n = newNoteName(); notes[n] = '<p></p>'; activeNote = n; loadNote(); save(); ed.focus(); };
$('edList').onchange = e => { activeNote = e.target.value; loadNote(); save(); };
$('edTitle').addEventListener('keydown', e => { if(e.key === 'Enter'){ e.preventDefault(); saveNote(); } });
$('edDel').onclick = () => showModal('Delete this note?', '\u201C' + activeNote + '\u201D will be removed.', [['Cancel','cancel'], ['Delete note','delNote', true]]);
MODAL.delNote = () => { delete notes[activeNote]; if(!Object.keys(notes).length) notes['Untitled note'] = '<p></p>'; activeNote = Object.keys(notes)[0]; loadNote(); save(); };
$('popNote').onclick = () => { if(!currentRow) return; const n = newNoteName(); notes[n] = rowText(currentRow).split('\n').map(l => '<p>' + esc(l) + '</p>').join(''); activeNote = n; loadNote(); save(); closePopup(); pinNotes(); toast('Row added as \u201C' + n + '\u201D'); };

/* ---- single-record view: clickable rows + action bar at the bottom ---- */
const origDel = $('popDelete').onclick;
function confirmDelete(){ showModal('Delete this row?', 'It is removed from the database. The original CSV is not changed. This cannot be undone.', [['Cancel','cancel'], ['Delete row','rowDel', true]]); }
MODAL.rowDel = () => origDel();
$('popDelete').onclick = () => { if(currentRow) confirmDelete(); };
$('popPrint').onclick = () => {
  const r = currentRow || table[0]; if(!r) return; let pa = $('printArea'); if(!pa){ pa = document.createElement('div'); pa.id = 'printArea'; document.body.appendChild(pa); }
  pa.innerHTML = '<h2>' + esc(biz.textContent) + '</h2><table border="1" cellpadding="6" style="border-collapse:collapse;font:14px sans-serif">' + db.head.map((h, i) => '<tr><th align="left">' + esc(h) + '</th><td>' + esc(r[i] == null ? '' : r[i]) + '</td></tr>').join('') + '</table>';
  window.print();
};
function rowAct(k){ const r = table[0]; if(!r) return; currentRow = r;
  if(k === 'open') openPopup(r); else if(k === 'copy') $('popCopy').onclick(); else if(k === 'print') $('popPrint').onclick();
  else if(k === 'note') $('popNote').onclick(); else if(k === 'del') confirmDelete(); else clearSearch(); }
function decorate(){
  const old = card.querySelector('.rowbar');
  if(allBox.checked || !table.length || !out.firstChild){ if(old) old.remove(); return; }
  const t = out.querySelector('table.grid');
  if(t){ t.onclick = null; [...t.rows].forEach(tr => { if([...tr.cells].some(c => c.tagName === 'TD')){ tr.classList.add('click'); tr.onclick = () => selectRow(tr); tr.ondblclick = () => openPopup(table[0]); } }); }
  if(old) return;
  const bar = document.createElement('div'); bar.className = 'rowbar';
  [['Open record','open',1], ['Copy row','copy'], ['Print','print'], ['+ Note','note'], ['Delete row','del'], ['Close','close']].forEach(([l, k, p]) => { const b = document.createElement('button'); b.className = 'btn' + (p ? ' primary' : ''); b.textContent = l; b.onclick = () => rowAct(k); bar.appendChild(b); });
  card.insertBefore(bar, pager);
}
const mo = new MutationObserver(decorate); mo.observe(out, {childList:true}); mo.observe(stateEl, {childList:true, characterData:true, subtree:true});


/* ===================== desktop (Python) data layer ===================== */
async function getJ(u){ return (await fetch(u)).json(); }
async function postJ(u, body){ return (await fetch(u, {method:'POST', headers:{'X-RS':'1'}, body: body === undefined ? '' : body})).json(); }
let persistT = null, persistPending = {};
function persistState(part){ Object.assign(persistPending, part); clearTimeout(persistT); persistT = setTimeout(() => { const p = persistPending; persistPending = {}; postJ('/state', JSON.stringify(p)).catch(() => {}); }, 400); }
function persist(o){ persistState({ui: o}); }
const enc = encodeURIComponent;
let INFO = {}, rowOffset = 0, turn = 0;
function fmtSize(b){ return b > 1073741824 ? (b / 1073741824).toFixed(2) + ' GB' : b > 1048576 ? (b / 1048576).toFixed(1) + ' MB' : (b / 1024).toFixed(1) + ' KB'; }

async function refreshInfo(){
  INFO = await getJ('/info');
  Object.assign(db, {name: INFO.source || '', bin: INFO.bin || '', source: INFO.source || '', head: INFO.head || [], keyCol: INFO.keycol || 0, created: INFO.created || '', size: INFO.size || 0, n: INFO.records || 0, rows: []});
  renderPill();
  if(!db.n) stateEl.textContent = 'No database yet \u2014 File \u25B8 New CSV database\u2026 to build one from a CSV.';
}
function renderPill(){
  pillShort.textContent = db.n ? '(' + db.n.toLocaleString() + ' records)' : '(no database)';
  pill.classList.toggle('warn', !db.n);
  const f = db.n ? [['Database', db.bin], ['Source', db.source], ['Records', db.n.toLocaleString()], ['Key column', db.head[db.keyCol] || ''], ['Created', db.created], ['Size', fmtSize(db.size)]] : [['Status', 'No database loaded']];
  pillFields.innerHTML = f.map(([l, v]) => '<span><span class="lbl">' + l + '</span><b>' + esc(v) + '</b></span>').join('');
}

/* ---- search: one exact-key lookup on the server (hash table, O(1)) ---- */
async function search(){
  if(allBox.checked){ filterRows(); return; }
  const key = q.value.trim(); if(!key){ clearSearch(); return; }
  if(!db.n){ stateEl.textContent = 'No database open \u2014 File \u25B8 New CSV database\u2026'; return; }
  const mine = ++turn; const r = await getJ('/find?q=' + enc(key)); if(mine !== turn) return;
  if(r.row){ table = [r.row]; pager.hidden = true; draw(); stateEl.textContent = '1 match \u00B7 ' + db.head[db.keyCol] + ': ' + r.row[db.keyCol]; stateEl.className = 'state hit'; }
  else { table = []; pager.hidden = true; draw(); stateEl.textContent = 'No record for \u201C' + rawClean(key) + '\u201D in ' + db.head[db.keyCol] + ' (exact key only)'; stateEl.className = 'state miss'; }
}
/* ---- whole table: paged from the server, 100 rows a page, any size ---- */
async function filterRows(){
  if(!db.n){ stateEl.textContent = 'No database open \u2014 File \u25B8 New CSV database\u2026'; return; }
  const term = q.value.trim(), mine = ++turn;
  if(term){
    const f = await getJ('/find?q=' + enc(term)); if(mine !== turn) return;
    if(f.row){ table = [f.row]; rowOffset = 0; stateEl.className = 'state hit'; stateEl.textContent = 'Exact key found \u2014 clear the box to browse all rows'; pager.hidden = true; renderTableOnly(); return; }
  }
  const r = await getJ('/rows?page=' + page); if(mine !== turn) return;
  if(r.error){ stateEl.textContent = r.error; return; }
  table = r.rows; rowOffset = r.first;
  if(sortCol >= 0){ const num = v => { const x = parseFloat(String(v).replace(/[^0-9.\-]/g, '')); return isNaN(x) ? null : x; };
    table.sort((a, b) => { const x = num(a[sortCol]), y = num(b[sortCol]); if(x !== null && y !== null) return (x - y) * sortDir; return String(a[sortCol]).localeCompare(String(b[sortCol]), undefined, {numeric:true}) * sortDir; }); }
  stateEl.className = 'state'; stateEl.textContent = term ? 'No exact key \u201C' + rawClean(term) + '\u201D \u2014 showing all rows' : '';
  pager.hidden = false; pg.textContent = 'Rows ' + (r.first + 1).toLocaleString() + ' to ' + (r.first + r.rows.length).toLocaleString() + ' of ' + r.slots.toLocaleString();
  prev.disabled = page === 0; next.disabled = r.first + 100 >= r.slots;
  renderTableOnly();
}
function renderTableOnly(){
  out.replaceChildren(); const t = document.createElement('table'); t.className = 'grid'; const tr = t.insertRow();
  { const th = document.createElement('th'); th.textContent = '#'; th.className = 'rn'; tr.appendChild(th); }
  db.head.forEach((h, i) => { const th = document.createElement('th'); th.textContent = h; th.className = 'sort';
    const ar = document.createElement('span'); ar.className = 'ar'; ar.textContent = i === sortCol ? (sortDir > 0 ? '\u25B2' : '\u25BC') : ''; th.appendChild(ar); th.onclick = () => sortCol0(i); tr.appendChild(th); });
  table.forEach((r, n) => { const row = t.insertRow(); row.classList.add('click'); const c0 = row.insertCell(); c0.className = 'rn'; c0.textContent = (rowOffset + n + 1).toLocaleString();
    r.forEach(x => { row.insertCell().textContent = x; }); row.onclick = () => selectRow(row); row.ondblclick = () => openPopup(r); });
  const wrap = document.createElement('div'); wrap.className = 'tw'; wrap.appendChild(t); out.appendChild(wrap);
}
function startTable(){ page = 0; sortCol = -1; sortDir = 1; filterRows(); }
function showResult(key){ q.value = key; search(); }

/* ---- build a database: native file picker, read in place, live progress ---- */
let pendingPath = null;
async function pickCSV(){ notesEl.classList.remove('open'); showSec('csv'); settings.classList.add('open'); const r = await postJ('/pick?kind=csv'); if(r.path) loadCols(r.path); }
async function loadCols(path){
  const c = await getJ('/columns?path=' + enc(path)); if(c.error){ $('csvHint').textContent = c.error; return; }
  pendingPath = path; $('csvName').textContent = path.split(/[\\/]/).pop() + ' (' + fmtSize(c.size) + ')';
  $('colSel').replaceChildren(...c.columns.map((n, i) => { const o = document.createElement('option'); o.value = i; o.textContent = n; return o; }));
  $('colRow').hidden = false; $('csvHint').textContent = 'Choose the column to search by. Every value in it must be different.';
}
$('csvChoose').onclick = pickCSV;
secs.csv.querySelector('.row').insertAdjacentHTML('afterend', '<div class="row"><input class="f" id="csvPath" placeholder="\u2026or paste the full path to a CSV"><button class="sb" id="csvPathGo">Load</button></div>');
$('csvPathGo').onclick = () => { const p = $('csvPath').value.trim().replace(/^["']|["']$/g, ''); if(p) loadCols(p); };
$('build').onclick = async () => {
  if(!pendingPath){ toast('Choose a CSV first'); return; }
  const bar = $('prog').querySelector('i'); $('prog').hidden = false; bar.style.width = '2%'; $('build').disabled = true;
  const r = await postJ('/build?path=' + enc(pendingPath) + '&col=' + $('colSel').value);
  if(r.error){ $('csvHint').textContent = r.error; $('build').disabled = false; $('prog').hidden = true; return; }
  const tick = async () => {
    const s = await getJ('/status'); bar.style.width = Math.max(2, s.pct || 0) + '%'; $('csvHint').textContent = s.msg || 'Working\u2026';
    if(s.running){ setTimeout(tick, 600); return; }
    $('build').disabled = false;
    if(s.error){ $('csvHint').textContent = s.error; $('prog').hidden = true; return; }
    await refreshInfo(); $('prog').hidden = true; $('colRow').hidden = true; pendingPath = null; $('csvName').textContent = 'none chosen';
    $('csvHint').textContent = 'Database ready: ' + db.n.toLocaleString() + ' records.'; clearSearch();
    showModal('Keep the CSV?', 'The database is built and the CSV is not needed to search. Keep it, or destroy it now (permanent). Keep it if you might forget the password: a reset rebuilds from the CSV.', [['Keep it','keep'], ['Destroy CSV','doDestroy']]);
  };
  tick();
};
async function pickDB(){ const r = await postJ('/pick?kind=bin'); if(!r.path) return; const o = await postJ('/opendb?path=' + enc(r.path)); if(o.error){ toast(o.error); return; } await refreshInfo(); clearSearch(); toast('Opened ' + db.bin); }
Object.assign(MENUS, {file: () => [['New CSV database\u2026','setcsv','\u2318O'], ['Open database (.bin)\u2026','opendb'], null, ['Business name\u2026','setgeneral','\u2318,'], ['Password & lock\u2026','setlock'], ['Lock now','lock','\u2318L'], null, ['Destroy CSV\u2026','destroycsv'], null, ['Quit RowSeek','closewin','\u2318W']]});
MENUS.app = () => [['About RowSeek','about'], null, ['Business name\u2026','setgeneral'], ['Password & lock\u2026','setlock'], ['Lock now','lock','\u2318L'], null, ['Quit RowSeek','closewin']];
Object.assign(ACTIONS, {
  open: pickCSV, import: pickCSV, opendb: pickDB,
  destroycsv: () => showModal('Destroy the original CSV?', 'This permanently deletes the CSV file you last built from. The database keeps working. If you ever forget the password you will have nothing to rebuild from.', [['Keep it','keep'], ['Destroy CSV','doDestroy']]),
  about: () => alert('RowSeek\nYour CSV, searchable in an instant and offline.\n\nData folder: ' + (INFO.datadir || '') + '\nThe CSV is never changed. Delete row only hides a row in RowSeek.'),
  closewin: () => showModal('Quit RowSeek?', 'Your database, notes and settings are saved.', [['Cancel','cancel'], ['Quit','doQuit', true]])
});
$('wClose').onclick = ACTIONS.closewin;
Object.assign(MODAL, {
  doDestroy: async () => { const r = await postJ('/destroycsv'); toast(r.error || 'CSV deleted'); },
  doQuit: () => { postJ('/quit').catch(() => {}); document.body.innerHTML = '<p style="padding:40px;font:16px sans-serif">RowSeek has closed. You can close this window.</p>'; },
  doReset: async () => { await postJ('/reset'); location.reload(); },
  rowDel: async () => { const r = currentRow; if(!r) return; await postJ('/delete', JSON.stringify({key: r[db.keyCol]})); closePopup(); table = []; out.replaceChildren(); await refreshInfo(); if(allBox.checked) filterRows(); else { stateEl.className = 'state'; stateEl.textContent = 'Row removed from RowSeek (your CSV is unchanged).'; } }
});

/* ---- wallpapers saved on disk, so they survive a restart ---- */
$('wFile').onchange = async e => {
  const f = e.target.files[0]; if(!f) return; if(f.size > 20e6){ toast('That image is over 20 MB'); return; }
  const r = await (await fetch('/wallup?ext=' + enc((f.name.split('.').pop() || 'jpg').toLowerCase()), {method:'POST', headers:{'X-RS':'1'}, body: f})).json();
  if(r.error){ toast(r.error); return; } setWall(r.url, ''); save();
};
function setWallFolder(n, path, apply){ wallFiles = Array.from({length: n}, (_, i) => '/wallimg?i=' + i); wallIdx = 0;
  $('wFolderName').textContent = n ? n + ' image' + (n === 1 ? '' : 's') + ' in ' + path.split(/[\\/]/).pop() : 'no images in that folder'; if(n && apply){ setWall(wallFiles[0], ''); save(); } }
$('wFolder').onclick = async () => { const r = await postJ('/pick?kind=folder'); if(!r.path) return; const w = await postJ('/wallfolder?path=' + enc(r.path)); if(w.error){ toast(w.error); return; } setWallFolder(w.count, r.path, true); };
function nextWall(){ if(!wallFiles.length) return; wallIdx = (wallIdx + 1) % wallFiles.length; setWall(wallFiles[wallIdx], ''); save(); }
$('wDir').onchange = null;

(async () => {
  await refreshInfo(); if(INFO.wallfolder) setWallFolder(INFO.wallcount, INFO.wallfolder, false);
  if(saved.all && db.n){ allBox.checked = true; startTable(); }
})();
/* ---------- boot ---------- */
buildIndex(db.rows, db.keyCol);
table = []; pager.hidden = true; stateEl.textContent = 'Type a key and press Search, or tick \u201CView whole table\u201D to browse all records.'; stateEl.className = 'state';
if(saved.all) allBox.checked = true;
if(allBox.checked) startTable();
save();
</script>
</body>
</html>
"""

# ============================================================ app layer
STATEF = os.path.join(HERE, "state.json")
DBDIR = os.path.join(HERE, "databases")
WALLDIR = os.path.join(HERE, "wallpapers")
IMG = {".jpg": "image/jpeg", ".jpeg": "image/jpeg", ".png": "image/png", ".webp": "image/webp", ".gif": "image/gif", ".bmp": "image/bmp"}
STATE = {"ui": None, "auth": None, "db": "", "lastcsv": "", "wallfolder": ""}
DELETED = set()
status.update({"running": False, "error": "", "pct": 0})


def load_state():
    try:
        with open(STATEF, encoding="utf-8") as f:
            STATE.update(json.load(f))
    except (OSError, ValueError):
        pass


def save_state():
    tmp = STATEF + ".tmp"
    with open(tmp, "w", encoding="utf-8") as f:
        json.dump(STATE, f)
    os.replace(tmp, STATEF)


def deleted_path():
    return (STATE["db"] or DB) + ".deleted.json"


def open_db(path):
    global db
    new = Database(path)
    with lock:
        if db:
            db.m.close()
        db = new
        STATE["db"] = path
        DELETED.clear()
        try:
            with open(deleted_path(), encoding="utf-8") as f:
                DELETED.update(json.load(f))
        except (OSError, ValueError):
            pass
    save_state()


def run_build(path, col):
    global db
    try:
        status.update(running=True, error="", pct=0, msg="Starting")
        with open(path, newline="", encoding="utf-8-sig") as f:
            header = next(csv.reader(f))
        stem = re.sub(r"[^A-Za-z0-9._ -]", "_", os.path.splitext(os.path.basename(path))[0]) or "data"
        os.makedirs(DBDIR, exist_ok=True)
        with tempfile.TemporaryDirectory(dir=HERE, prefix="rstmp-") as work:
            new = build(path, header[col], work, os.path.basename(path))
            target = os.path.join(DBDIR, stem + ".bin")
            with lock:
                if db:
                    db.m.close()
                    db = None
                if os.path.exists(target):
                    os.chmod(target, 0o644)
                os.replace(new, target)
                os.chmod(target, 0o444)
            try:
                os.remove(target + ".deleted.json")
            except OSError:
                pass
            STATE["lastcsv"] = path
            open_db(target)
        status.update(msg="Done", pct=100)
    except Exception as e:
        status["error"] = str(e) or e.__class__.__name__
    finally:
        status["running"] = False
        build_lock.release()


TKCODE = ("import sys,tkinter as t;from tkinter import filedialog as d;r=t.Tk();r.withdraw();r.attributes('-topmost',True);"
          "k=sys.argv[1];print(d.askdirectory() if k=='folder' else d.askopenfilename(filetypes=[('Files',sys.argv[2]),('All','*')]))")


def pick(kind):
    """Native file/folder chooser, so a 5 GB CSV is read in place and never uploaded."""
    pat = {"csv": "*.csv *.tsv *.txt", "bin": "*.bin"}.get(kind, "*")
    prompt = {"csv": "Choose the CSV file", "bin": "Choose a RowSeek database (.bin)", "folder": "Choose a folder of images"}[kind]
    flags = {"creationflags": 0x08000000} if os.name == "nt" else {}
    cmd = None
    if sys.platform == "darwin":
        cmd = ["osascript", "-e", 'POSIX path of (choose %s with prompt "%s")' % ("folder" if kind == "folder" else "file", prompt)]
    elif os.name == "nt":
        ps = "Add-Type -AssemblyName System.Windows.Forms;" + (
            '$d=New-Object System.Windows.Forms.FolderBrowserDialog;if($d.ShowDialog() -eq "OK"){$d.SelectedPath}' if kind == "folder" else
            '$d=New-Object System.Windows.Forms.OpenFileDialog;$d.Title="%s";$d.Filter="Files|%s|All files|*.*";if($d.ShowDialog() -eq "OK"){$d.FileName}' % (prompt, pat.replace(" ", ";")))
        cmd = ["powershell", "-NoProfile", "-STA", "-Command", ps]
    elif shutil.which("zenity"):
        cmd = ["zenity", "--file-selection", "--title=" + prompt] + (["--directory"] if kind == "folder" else [])
    for attempt in (cmd, [sys.executable, "-c", TKCODE, kind, pat]):
        if not attempt:
            continue
        try:
            r = subprocess.run(attempt, capture_output=True, text=True, timeout=900, **flags)
        except Exception:
            continue
        if r.returncode == 0 or "cancel" in (r.stderr or "").lower():
            return r.stdout.strip().splitlines()[-1].strip() if r.stdout.strip() else ""
    return ""


def wall_list():
    p = STATE.get("wallfolder") or ""
    try:
        return sorted(n for n in os.listdir(p) if os.path.splitext(n)[1].lower() in IMG and not n.startswith("."))
    except OSError:
        return []


class Handler(BaseHTTPRequestHandler):
    def log_message(self, *a):
        pass

    def send(self, obj, kind="application/json; charset=utf-8", raw=None, code=200):
        body = raw if raw is not None else json.dumps(obj).encode("utf-8")
        self.send_response(code)
        self.send_header("Content-Type", kind)
        self.send_header("Content-Length", str(len(body)))
        self.end_headers()
        self.wfile.write(body)

    def local(self):
        return self.headers.get("Host") in (f"127.0.0.1:{PORT}", f"localhost:{PORT}")

    def info(self):
        d = {"datadir": HERE, "records": 0, "wallcount": len(wall_list()), "wallfolder": STATE.get("wallfolder", "")}
        if db:
            d.update(records=max(0, db.n - len(DELETED)), head=db.meta["head"], keycol=db.meta["col"], source=db.meta["source"],
                     created=db.meta["created"], size=db.size, bin=os.path.basename(STATE["db"] or DB))
        return d

    def file(self, path, kind):
        try:
            with open(path, "rb") as f:
                raw = f.read()
        except OSError:
            return self.send_error(404)
        self.send(None, kind, raw=raw)

    def do_GET(self):
        if not self.local():
            return self.send_error(403)
        url = urlparse(self.path)
        a = parse_qs(url.query)
        try:
            if url.path == "/":
                st = json.dumps({"ui": STATE["ui"], "auth": STATE["auth"]}).replace("</", "<\\/")
                return self.send(None, "text/html; charset=utf-8", raw=PAGE.replace("__RS_STATE__", st).encode("utf-8"))
            if url.path == "/status":
                return self.send(status)
            if url.path == "/info":
                return self.send(self.info())
            if url.path == "/find":
                with lock:
                    if not db:
                        return self.send({"error": "No database open", "row": None})
                    key = a.get("q", [""])[0]
                    row = db.find(key)
                    if row and norm(row[db.meta["col"]]) in DELETED:
                        row = None
                    return self.send({"row": row})
            if url.path == "/rows":
                with lock:
                    if not db:
                        return self.send({"error": "No database open"})
                    first = max(0, int(a.get("page", ["0"])[0])) * 100
                    col = db.meta["col"]
                    recs = [db.record(i) for i in range(first, min(first + 100, db.n))]
                    recs = [r for r in recs if norm(r[col]) not in DELETED]
                    return self.send({"rows": recs, "first": first, "n": max(0, db.n - len(DELETED)), "slots": db.n})
            if url.path == "/columns":
                path = a.get("path", [""])[0]
                with open(path, newline="", encoding="utf-8-sig") as f:
                    cols = next(csv.reader(f))
                if len(set(cols)) != len(cols):
                    return self.send({"error": "Column names must all be different."})
                return self.send({"columns": cols, "size": os.path.getsize(path)})
            if url.path.startswith("/wall/"):
                name = os.path.basename(url.path)
                return self.file(os.path.join(WALLDIR, name), IMG.get(os.path.splitext(name)[1].lower(), "application/octet-stream"))
            if url.path == "/wallimg":
                names = wall_list()
                i = int(a.get("i", ["0"])[0])
                if not 0 <= i < len(names):
                    return self.send_error(404)
                return self.file(os.path.join(STATE["wallfolder"], names[i]), IMG[os.path.splitext(names[i])[1].lower()])
        except Exception as e:
            return self.send({"error": str(e)})
        self.send_error(404)

    def do_POST(self):
        if not self.local() or self.headers.get("X-RS") != "1":
            return self.send_error(403)
        url = urlparse(self.path)
        q = parse_qs(url.query)
        left = int(self.headers.get("Content-Length") or 0)
        try:
            if url.path == "/state":
                data = json.loads(self.rfile.read(left).decode("utf-8") or "{}")
                for k in ("ui", "auth"):
                    if k in data:
                        STATE[k] = data[k]
                save_state()
                return self.send({"ok": True})
            if url.path == "/pick":
                return self.send({"path": pick(q.get("kind", ["csv"])[0])})
            if url.path == "/build":
                if not build_lock.acquire(blocking=False):
                    raise ValueError("Another import is already running")
                threading.Thread(target=run_build, args=(q["path"][0], int(q["col"][0])), daemon=True).start()
                return self.send({"started": True})
            if url.path == "/opendb":
                open_db(q["path"][0])
                return self.send({"ok": True})
            if url.path == "/delete":
                key = norm(json.loads(self.rfile.read(left).decode("utf-8"))["key"])
                with lock:
                    DELETED.add(key)
                    with open(deleted_path(), "w", encoding="utf-8") as f:
                        json.dump(sorted(DELETED), f)
                return self.send({"ok": True})
            if url.path == "/destroycsv":
                p = STATE.get("lastcsv")
                if not p or not os.path.exists(p):
                    raise ValueError("The original CSV is no longer where it was.")
                os.remove(p)
                STATE["lastcsv"] = ""
                save_state()
                return self.send({"ok": True})
            if url.path == "/wallup":
                ext = "." + re.sub(r"[^a-z0-9]", "", q.get("ext", ["jpg"])[0].lower())
                if ext not in IMG or left > 20_000_000:
                    raise ValueError("Use a JPG, PNG, WEBP, GIF or BMP under 20 MB")
                os.makedirs(WALLDIR, exist_ok=True)
                name = uuid.uuid4().hex + ext
                with open(os.path.join(WALLDIR, name), "wb") as f:
                    f.write(self.rfile.read(left))
                return self.send({"url": "/wall/" + name})
            if url.path == "/wallfolder":
                p = q["path"][0]
                if not os.path.isdir(p):
                    raise ValueError("That folder was not found")
                STATE["wallfolder"] = p
                save_state()
                return self.send({"count": len(wall_list())})
            if url.path == "/reset":
                with lock:
                    global db
                    if db:
                        db.m.close()
                        db = None
                    shutil.rmtree(DBDIR, ignore_errors=True)
                    for p in (DB, DB + ".deleted.json", STATEF):
                        try:
                            os.chmod(p, 0o644)
                            os.remove(p)
                        except OSError:
                            pass
                    DELETED.clear()
                    STATE.update({"ui": None, "auth": None, "db": "", "lastcsv": "", "wallfolder": ""})
                return self.send({"ok": True})
            if url.path == "/quit":
                self.send({"ok": True})
                threading.Timer(0.3, lambda: os._exit(0)).start()
                return
            self.send_error(404)
        except Exception as e:
            self.send({"error": str(e)})


def start_server():
    global PORT, db
    csv.field_size_limit(10_000_000)
    for d in (HERE, DBDIR, WALLDIR):
        os.makedirs(d, exist_ok=True)
    load_state()
    for old in os.listdir(HERE):
        if old.startswith("rstmp-"):
            shutil.rmtree(os.path.join(HERE, old), ignore_errors=True)
    p = STATE["db"] or (DB if os.path.exists(DB) else "")
    if p and os.path.exists(p):
        try:
            open_db(p)
        except Exception as e:
            print("WARNING:", e)
    for port in range(8000, 8011):
        try:
            server = ThreadingHTTPServer(("127.0.0.1", port), Handler)
            PORT = port
            break
        except OSError:
            continue
    else:
        raise SystemExit("No free port between 8000 and 8010")
    threading.Thread(target=server.serve_forever, daemon=True).start()
    return server


def main():
    start_server()
    url = f"http://127.0.0.1:{PORT}"
    print(f"RowSeek data folder: {HERE}")
    try:
        import webview
        webview.create_window("RowSeek", url, width=1280, height=820, min_size=(760, 540))
        webview.start()
    except ImportError:
        print(f"RowSeek is running at {url}  (install pywebview for a native window)")
        webbrowser.open(url)
        try:
            threading.Event().wait()
        except KeyboardInterrupt:
            pass


if __name__ == "__main__":
    main()
