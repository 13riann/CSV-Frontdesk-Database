"""KeyVault: CSV -> read-only .bin with a minimal perfect hash. Standard library only.
Run it, then use the page that opens at http://127.0.0.1:8000"""
import time, unicodedata, array, csv, hashlib, json, mmap, os, shutil, struct, tempfile, threading, webbrowser
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from urllib.parse import urlparse, parse_qs

HERE = os.path.dirname(os.path.abspath(__file__))
DB = os.path.join(HERE, "vault.bin")
CFG, WALL = os.path.join(HERE, "settings.json"), os.path.join(HERE, "wallpaper.img")
PORT, MAX_KEYS = 8000, 100_000_000
FILES, SUBS, LAMBDA = 128, 40, 3
PARTS = FILES * SUBS
HEAD = struct.Struct("<8sQQQQ32s")   # magic, keys, disp pos, offsets pos, data pos, sha256
PART = struct.Struct("<QIIQ")        # first slot, keys, buckets, disp index
M64 = (1 << 64) - 1
lock, build_lock = threading.Lock(), threading.Lock()
db, status = None, {"msg": ""}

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
        elif group:                       # single key: point straight at a free slot
            if free is None:
                free = (i for i in range(n) if slots[i] is None)
            p = next(free)
            slots[p], disp[b] = group[0][2], -p - 1
    return disp, slots

def build(csv_path, column, work, source):
    spill = [open(os.path.join(work, f"s{i}"), "w+b") for i in range(FILES)]
    total = 0
    with open(csv_path, newline="", encoding="utf-8-sig") as f:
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
            spill[h[0] % FILES].write(struct.pack("<QQQI", *h, len(rec)) + rec)
            total += 1
            if total > MAX_KEYS:
                raise ValueError("More than 100 million keys")
            if total % 100000 == 0:
                status["msg"] = f"Read {total:,} rows"
    if not total:
        raise ValueError("The CSV has no data rows")
    names = ["table", "disp", "offs", "data"]
    out = {k: open(os.path.join(work, k), "w+b") for k in names}
    first = dindex = datapos = 0
    for i, s in enumerate(spill):
        status["msg"] = f"Building hash: {i * 100 // FILES}%"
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
                out["data"].write(struct.pack("<I", len(rec)) + rec)
                datapos += 4 + len(rec)
            first += len(slots)
            dindex += len(disp)
    status["msg"] = "Writing the database"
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
                           "created": time.strftime("%d/%m/%Y %H:%M")}).encode()
        meta += struct.pack("<I", len(meta))
        sha.update(meta)
        f.write(meta)
        f.seek(0)
        f.write(start + sha.digest())
        f.flush()
        os.fsync(f.fileno())
    return tmp

class Database:
    def __init__(self, path):
        with open(path, "rb") as f:
            self.m = mmap.mmap(f.fileno(), 0, access=mmap.ACCESS_READ)
        magic, self.n, self.dpos, self.opos, self.data, digest = HEAD.unpack_from(self.m)
        sha = hashlib.sha256(self.m[:40])
        for i in range(HEAD.size, len(self.m), 1 << 20):
            sha.update(self.m[i:i + (1 << 20)])
        if magic != b"KVAULT02" or sha.digest() != digest:
            raise ValueError("vault.bin is damaged or has been changed")
        size = struct.unpack("<I", self.m[-4:])[0]
        self.meta = json.loads(self.m[-4 - size:-4])

    def record(self, slot):
        off = self.data + struct.unpack_from("<Q", self.m, self.opos + 8 * slot)[0]
        size = struct.unpack_from("<I", self.m, off)[0]
        return json.loads(self.m[off + 4:off + 4 + size])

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

PAGE = """<!doctype html><meta charset="utf-8"><meta name="viewport" content="width=device-width">
<title>KeyVault</title><style>
:root{color-scheme:light dark}[hidden]{display:none!important}
body{font:16px Arial,sans-serif;margin:0;padding:16px 16px 60px;text-align:center;min-height:100vh;box-sizing:border-box;background:Canvas center/cover fixed}
nav{text-align:right}main,#set{background:Canvas;border-radius:14px;padding:16px}main{margin:8vh auto;width:fit-content;max-width:96%}
#set{margin-left:auto;max-width:420px;text-align:left}h1{font-size:46px;font-weight:400;margin:8px}
button,input,select{font:inherit;padding:8px 12px;margin:4px}#q{width:min(440px,80vw);border-radius:30px;border:1px solid #888}
#out{overflow-x:auto}table{margin:12px auto;border-collapse:collapse;text-align:left}th,td{border:1px solid #8886;padding:7px 11px;white-space:pre-wrap}
footer{position:fixed;bottom:0;left:0;right:0;padding:10px;background:Canvas;font-size:14px}</style>
<nav><button id="bSet">&#9881; Setup</button></nav>
<div id="set" hidden>Name <input id="name"><button id="save">Save</button><br>
Wallpaper <input type="file" id="wall" accept="image/*"><button id="noWall">Remove wallpaper</button><hr>
New CSV <input type="file" id="file" accept=".csv"><br>
<span id="pick" hidden>Search column <select id="col"></select><button id="go">Build database</button></span>
<p id="s"></p></div>
<main><h1 id="title">KeyVault</h1><input id="q" placeholder="Search"><button id="find">&#128269; Search</button><button id="clear">&#10005; Clear</button>
<div><select id="view"><option value="h">Horizontal</option><option value="v">Vertical</option></select>
<label><input type="checkbox" id="all">View whole table</label></div>
<p id="a"></p><div id="out"></div><div id="pager" hidden><button id="prev">Previous</button><span id="pg"></span><button id="next">Next</button></div></main>
<footer id="foot"></footer>
<script>
const $=i=>document.getElementById(i),H={'X-KV':'1'};let head=[],rows=[],page=0,total=0,turn=0;
const get=async u=>(await fetch(u)).json(),post=async(u,b)=>(await fetch(u,{method:'POST',headers:H,body:b})).json();
async function info(){const r=await get('/info');$('title').textContent=document.title=r.name;$('name').value=r.name;$('foot').textContent=r.text;total=r.n;
document.body.style.backgroundImage=r.wall?'url(/wallpaper?'+r.wall+')':'none'}
function draw(){$('out').replaceChildren();if(!rows.length)return;const t=document.createElement('table');
const add=(list,tag)=>{const tr=t.insertRow();for(const x of list)tr.appendChild(document.createElement(tag)).textContent=x};
if($('view').value=='h'||$('all').checked){add(head,'th');rows.forEach(r=>add(r,'td'))}
else head.forEach((h,i)=>{add([h,rows[0][i]],'td')});$('out').append(t)}
function clear(){turn++;rows=[];page=0;$('q').value='';$('a').textContent='';$('all').checked=false;$('pager').hidden=true;draw();$('q').focus()}
async function find(){const q=$('q').value.trim();if(!q)return;const mine=++turn;$('all').checked=false;$('pager').hidden=true;
const r=await get('/find?q='+encodeURIComponent(q));if(mine!=turn)return;head=r.head||[];rows=r.row?[r.row]:[];$('a').textContent=r.error||(r.row?'Yes, found':'No, not found');draw()}
async function all(){const mine=++turn,r=await get('/rows?page='+page);if(mine!=turn)return;head=r.head||[];rows=r.rows||[];$('a').textContent=r.error||'';draw();
$('pager').hidden=!rows.length;$('pg').textContent='Rows '+(page*100+1)+' to '+(page*100+rows.length)+' of '+total;$('prev').disabled=!page;$('next').disabled=page*100+rows.length>=total}
$('find').onclick=find;$('clear').onclick=clear;$('q').onkeydown=e=>{if(e.key=='Enter')find()};
onkeydown=e=>{if(e.key=='Escape')clear()};
$('view').onchange=draw;$('all').onchange=()=>{if($('all').checked){page=0;all()}else clear()};
$('prev').onclick=()=>{page--;all()};$('next').onclick=()=>{page++;all()};
function reset(){$('file').value=$('wall').value='';$('pick').hidden=true;$('s').textContent=''}
$('bSet').onclick=()=>{clear();reset();$('set').hidden=!$('set').hidden};
$('save').onclick=async()=>{await post('/name',$('name').value);info()};
$('wall').onchange=async()=>{const r=await post('/wallpaper',$('wall').files[0]);$('s').textContent=r.error||'';info()};
$('noWall').onclick=async()=>{await post('/wallpaper','');info()};
$('file').onchange=async()=>{const f=$('file').files[0];if(!f)return;const r=await post('/columns',f.slice(0,65536));
if(r.error){$('s').textContent=r.error;return}$('col').replaceChildren(...r.columns.map(c=>new Option(c,c)));$('pick').hidden=false};
$('go').onclick=async()=>{if(!confirm('Replace the current database?'))return;const f=$('file').files[0];$('go').disabled=true;clear();
$('s').textContent='Copying the file...';const timer=setInterval(async()=>{const m=(await get('/status')).msg;if(m)$('s').textContent=m},1000);
let r;try{r=await post('/build?col='+encodeURIComponent($('col').value)+'&name='+encodeURIComponent(f.name),f)}catch(e){r={error:'The import was interrupted'}}
clearInterval(timer);$('go').disabled=false;await info();if(r.error){$('s').textContent=r.error}else{reset();$('set').hidden=true;$('a').textContent='Database ready. You can now remove the CSV.'}};
info();
</script>"""

def settings():
    try:
        with open(CFG) as f:
            return json.load(f)
    except (OSError, ValueError):
        return {"name": "KeyVault"}

class Handler(BaseHTTPRequestHandler):
    def log_message(self, *a):      # do not log searched keys
        pass

    def send(self, obj, kind="application/json"):
        body = (obj if kind == "text/html" else json.dumps(obj)).encode()
        self.send_response(200)
        self.send_header("Content-Type", kind + "; charset=utf-8")
        self.send_header("Content-Length", str(len(body)))
        self.end_headers()
        self.wfile.write(body)

    def local(self):
        return self.headers.get("Host") in (f"127.0.0.1:{PORT}", f"localhost:{PORT}")

    def do_GET(self):
        if not self.local():
            return self.send_error(403)
        url = urlparse(self.path)
        if url.path == "/":
            self.send(PAGE, "text/html")
        elif url.path == "/status":
            self.send(status)
        elif url.path == "/info":
            text = (f"{db.meta['source']} database ready. {db.n:,} records. Created {db.meta['created']}"
                    if db else "No database yet. Use Setup to import a CSV.")
            wall = os.path.getmtime(WALL) if os.path.exists(WALL) else 0
            self.send({"name": settings()["name"], "text": text, "n": db.n if db else 0, "wall": wall})
        elif url.path == "/wallpaper" and os.path.exists(WALL):
            with open(WALL, "rb") as f:
                body = f.read()
            self.send_response(200)
            self.send_header("Content-Type", "image/jpeg")
            self.send_header("Content-Length", str(len(body)))
            self.end_headers()
            self.wfile.write(body)
        elif url.path in ("/find", "/rows"):
            args = parse_qs(url.query)
            with lock:
                if not db:
                    return self.send({"error": "Import a CSV first"})
                if url.path == "/find":
                    self.send({"head": db.meta["head"], "row": db.find(args.get("q", [""])[0])})
                else:
                    first = max(0, int(args["page"][0])) * 100
                    rows = [db.record(i) for i in range(first, min(first + 100, db.n))]
                    self.send({"head": db.meta["head"], "rows": rows})
        else:
            self.send_error(404)

    def do_POST(self):
        global db
        if not self.local() or self.headers.get("X-KV") != "1":
            return self.send_error(403)
        url = urlparse(self.path)
        left = int(self.headers["Content-Length"])
        try:
            if url.path == "/name":
                name = self.rfile.read(min(left, 500)).decode("utf-8", "ignore").strip()
                with open(CFG, "w") as f:
                    json.dump({"name": name or "KeyVault"}, f)
                return self.send({"ok": True})
            if url.path == "/wallpaper":
                if left > 20_000_000:
                    self.close_connection = True
                    raise ValueError("Wallpaper must be under 20 MB")
                if left:
                    with open(WALL, "wb") as f:
                        f.write(self.rfile.read(left))
                elif os.path.exists(WALL):
                    os.remove(WALL)
                return self.send({"ok": True})
            if url.path == "/columns":
                text = self.rfile.read(left).decode("utf-8-sig", "ignore")
                cols = next(csv.reader(text.splitlines(True)))
                if len(set(cols)) != len(cols):
                    raise ValueError("Column names must be unique")
                return self.send({"columns": cols})
            with tempfile.TemporaryDirectory(dir=HERE, prefix="kvtmp-") as work:
                path = os.path.join(work, "in.csv")
                with open(path, "wb") as f:
                    while left:
                        chunk = self.rfile.read(min(left, 1 << 20))
                        if not chunk:
                            raise ValueError("Upload stopped early")
                        f.write(chunk)
                        left -= len(chunk)
                if not build_lock.acquire(blocking=False):
                    raise ValueError("Another import is running")
                try:
                    q = parse_qs(url.query)
                    new = build(path, q["col"][0], work, q["name"][0])
                    with lock:
                        if db:
                            db.m.close()
                            db = None
                        if os.path.exists(DB):
                            os.chmod(DB, 0o644)
                        os.replace(new, DB)
                        os.chmod(DB, 0o444)
                        db = Database(DB)
                finally:
                    status["msg"] = ""
                    build_lock.release()
            self.send({"ok": True})
        except Exception as e:
            self.send({"error": str(e)})

if __name__ == "__main__":
    csv.field_size_limit(10_000_000)
    if os.path.exists(DB):
        try:
            db = Database(DB)
        except Exception as e:
            print("WARNING:", e)
    server = ThreadingHTTPServer(("127.0.0.1", PORT), Handler)
    for old in os.listdir(HERE):          # leftovers from an interrupted import
        if old.startswith("kvtmp-"):
            shutil.rmtree(os.path.join(HERE, old), ignore_errors=True)
    print(f"KeyVault running at http://127.0.0.1:{PORT}")
    webbrowser.open(f"http://127.0.0.1:{PORT}")
    server.serve_forever()
