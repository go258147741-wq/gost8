'use strict';
/*
 * ICO Host — hosting backend (Node.js 18+, no npm dependencies).
 * Tools needed on the host for bots: python3, node, php, javac/java, unzip.
 * Missing tools are reported at boot.
 * Run:  ADMIN_PASSWORD='a-strong-password' node server.js
 */
const http = require('http');
const fs = require('fs');
const path = require('path');
const crypto = require('crypto');
const { spawn, execFile, execFileSync } = require('child_process');
const { StringDecoder } = require('string_decoder');

const PORT = Number(process.env.PORT) || 3000;
const DATA = path.resolve(process.env.DATA_DIR || path.join(__dirname, 'data'));
const PUBLIC = path.join(__dirname, 'public');
const DB_FILE = path.join(DATA, 'db.json');
const DAY = 864e5, MB = 1024 * 1024, GB = 1024 * MB;
const MAX_BODY = 40 * MB;
const LIM = { site: 5 * MB, bot: 20 * MB, img: 2 * MB, avatar: 200 * 1024, files: 300, servers: 20 };
const FREE = { days: 10, gb: 3, ram: 512, cpu: 50 };
const TYPES = ['website', 'bot', 'photo'];
const LANGS = {
  py:   { name: 'Python',     entry: ['main.py', 'bot.py', 'app.py'], ext: '.py' },
  js:   { name: 'JavaScript', entry: ['index.js', 'bot.js', 'main.js'], ext: '.js' },
  php:  { name: 'PHP',        entry: ['index.php'], ext: '.php' },
  java: { name: 'Java',       entry: ['Main.java'], ext: '.java' },
};
const MIME = {
  '.html': 'text/html; charset=utf-8', '.htm': 'text/html; charset=utf-8', '.css': 'text/css; charset=utf-8',
  '.js': 'text/javascript; charset=utf-8', '.json': 'application/json', '.txt': 'text/plain; charset=utf-8',
  '.png': 'image/png', '.jpg': 'image/jpeg', '.jpeg': 'image/jpeg', '.gif': 'image/gif', '.webp': 'image/webp',
  '.svg': 'image/svg+xml', '.ico': 'image/x-icon', '.mp3': 'audio/mpeg', '.mp4': 'video/mp4', '.pdf': 'application/pdf',
  '.woff': 'font/woff', '.woff2': 'font/woff2', '.ttf': 'font/ttf',
};
const IMG_EXT = { 'image/png': '.png', 'image/jpeg': '.jpg', 'image/gif': '.gif', 'image/webp': '.webp' };
const CLK = 100;                     // kernel clock ticks per second (USER_HZ on Linux)
const SESSION_TTL = 30 * DAY;        // sessions expire after 30 days
const KEY_SCOPES = ['create', 'manage'];
const AUTH_WINDOW = 15 * 60e3, AUTH_MAX = 30;   // login attempts per IP per 15 minutes
const API_WINDOW = 60e3, API_MAX = 120;         // API requests per key per minute

for (const d of ['servers', 'images', 'tmp']) fs.mkdirSync(path.join(DATA, d), { recursive: true });

/* ================= Database (JSON file, atomic writes) ================= */
const freshDB = () => ({
  users: {}, servers: {}, links: {}, sessions: {}, apiKeys: {}, stats: { total: 0, daily: {} }, audit: [],
  config: { platformName: 'ICO Host', broadcast: null, adminHash: null },
});
// Maps keyed by user input get a null prototype, so names like "constructor" or "__proto__" are ordinary keys
const nullMap = o => Object.assign(Object.create(null), o || {});
let db = freshDB();
if (fs.existsSync(DB_FILE)) {
  let raw;
  try { raw = JSON.parse(fs.readFileSync(DB_FILE, 'utf8')); }
  catch (e) {
    // Refuse to start rather than overwrite a corrupted database with an empty one
    console.error(`[db] ملف ${DB_FILE} تالف ولا يمكن قراءته: ${e.message}`);
    process.exit(1);
  }
  db = { ...db, ...raw, config: { ...db.config, ...(raw.config || {}) } };
}
for (const k of ['users', 'servers', 'links', 'sessions', 'apiKeys']) db[k] = nullMap(db[k]);
db.stats = { total: 0, ...db.stats };
db.stats.daily ||= {};
db.audit ||= [];

function writeDB() {
  const tmp = DB_FILE + '.tmp';
  try { fs.writeFileSync(tmp, JSON.stringify(db)); fs.renameSync(tmp, DB_FILE); }
  catch (e) { console.error('[db] فشل حفظ قاعدة البيانات:', e.message); }
}
let saveTimer = null;
// Throttled: at most one write every 500 ms, so constant bot logging cannot postpone saves forever
const saveDB = () => { if (!saveTimer) saveTimer = setTimeout(() => { saveTimer = null; writeDB(); }, 500); };

/* ================= Helpers ================= */
const now = () => Date.now();
const rnd = n => crypto.randomBytes(n).toString('hex');
const sha256 = s => crypto.createHash('sha256').update(s).digest('hex');
const httpErr = (status, msg) => Object.assign(new Error(msg), { status });
const srvDir = id => path.join(DATA, 'servers', id);
const validUser = u => /^[A-Za-z0-9_.-]{3,20}$/.test(u) && u.toLowerCase() !== 'admin';
const validPass = p => p.length >= 4 && !/[؀-ۿ]/.test(p);
const hashPass = (p, salt = rnd(16)) => salt + ':' + crypto.scryptSync(String(p), salt, 64).toString('hex');
const checkPass = (p, stored) => {
  if (typeof stored !== 'string' || !stored.includes(':')) return false;
  const [salt, h] = stored.split(':');
  const a = crypto.scryptSync(String(p), salt, 64), b = Buffer.from(h, 'hex');
  return a.length === b.length && crypto.timingSafeEqual(a, b);
};
const mimeOf = f => MIME[path.extname(f).toLowerCase()] || 'application/octet-stream';

function safeRel(p) {
  if (typeof p !== 'string') return null;
  const parts = p.replace(/\\/g, '/').split('/').filter(x => x && x !== '.');
  if (!parts.length || parts.length > 6 || parts.some(x => x === '..' || x.includes('\0'))) return null;
  return parts.join('/');
}
function inDir(dir, rel) {
  if (typeof rel !== 'string') return null;
  const base = path.resolve(dir);
  const full = path.resolve(base, rel);
  return full.startsWith(base + path.sep) ? full : null;
}
function dirSize(dir) {
  let t = 0;
  try {
    for (const e of fs.readdirSync(dir, { withFileTypes: true })) {
      const p = path.join(dir, e.name);
      t += e.isDirectory() ? dirSize(p) : fs.statSync(p).size;
    }
  } catch {}
  return t;
}
function hasSymlink(dir) {
  for (const e of fs.readdirSync(dir, { withFileTypes: true })) {
    if (e.isSymbolicLink()) return true;
    if (e.isDirectory() && hasSymlink(path.join(dir, e.name))) return true;
  }
  return false;
}
function listFiles(dir) {
  const out = [];
  const walk = (d, prefix) => {
    for (const e of fs.readdirSync(d, { withFileTypes: true })) {
      if (out.length >= LIM.files) return;
      const rel = prefix ? prefix + '/' + e.name : e.name;
      if (e.isDirectory()) walk(path.join(d, e.name), rel);
      else out.push({ path: rel, size: fs.statSync(path.join(d, e.name)).size });
    }
  };
  if (fs.existsSync(dir)) walk(dir, '');
  return out;
}
function firstEntry(dir, lang) {
  const names = listFiles(dir).map(f => f.path);
  const L = LANGS[lang];
  if (!L) return '';
  return L.entry.find(n => names.includes(n)) || names.find(n => n.endsWith(L.ext)) || '';
}
function refreshSize(s) {
  s.size = s.type === 'photo' ? (s.images || []).reduce((t, i) => t + i.size, 0) : dirSize(srvDir(s.id));
}
function logLine(s, type, msg) {
  s.logs ||= [];
  s.logs.push({ t: now(), type, msg: String(msg).slice(0, 500) });
  if (s.logs.length > 300) s.logs.splice(0, s.logs.length - 300);
  saveDB();
}
function send(res, code, obj) {
  const body = JSON.stringify(obj);
  res.writeHead(code, { 'Content-Type': 'application/json; charset=utf-8', 'Content-Length': Buffer.byteLength(body) });
  res.end(body);
}
function text(res, code, msg) {
  if (res.headersSent) return res.end();
  res.writeHead(code, { 'Content-Type': 'text/plain; charset=utf-8' });
  res.end(msg);
}
function readBody(req) {
  return new Promise((resolve, reject) => {
    const chunks = [];
    let size = 0;
    req.on('data', c => {
      size += c.length;
      if (size > MAX_BODY) { reject(httpErr(413, 'الطلب أكبر من الحد المسموح')); req.destroy(); return; }
      chunks.push(c);
    });
    req.on('end', () => {
      if (!chunks.length) return resolve({});
      let v;
      try { v = JSON.parse(Buffer.concat(chunks).toString('utf8')); }
      catch { return reject(httpErr(400, 'بيانات JSON غير صالحة')); }
      resolve(v && typeof v === 'object' && !Array.isArray(v) ? v : {});
    });
    req.on('error', reject);
  });
}
// Fixed-window counter; returns true when the caller is over the limit
const authHits = new Map(), apiHits = new Map();
function hitBucket(map, key, max, windowMs) {
  const t = now();
  let r = map.get(key);
  if (!r || t > r.reset) { r = { n: 0, reset: t + windowMs }; map.set(key, r); }
  return ++r.n > max;
}
/* Client IP. Behind a reverse proxy set TRUST_PROXY=1 to read the first X-Forwarded-For address */
function clientIp(req) {
  const xf = process.env.TRUST_PROXY ? String(req.headers['x-forwarded-for'] || '').split(',')[0].trim() : '';
  return (xf || req.socket.remoteAddress || 'unknown').replace(/^::ffff:/, '');
}
const authLimited = req => hitBucket(authHits, clientIp(req), AUTH_MAX, AUTH_WINDOW);

/* ================= Captcha (built in, no external service) ================= */
const CAP_TTL = 3 * 60e3, CAP_MAX = 5000;
const CAP_CHARS = 'ABCDEFGHJKMNPQRSTUVWXYZ23456789'; // no look-alikes (0/O, 1/I/L)
const CAP_COLORS = ['#818cf8', '#22d3ee', '#a78bfa', '#94a3b8'];
const captchas = new Map(); // id -> { answer, exp }

function newCaptcha() {
  if (captchas.size >= CAP_MAX) throw httpErr(429, 'طلبات كثيرة، حاول بعد قليل');
  const answer = Array.from({ length: 5 }, () => CAP_CHARS[crypto.randomInt(CAP_CHARS.length)]).join('');
  const id = rnd(16);
  captchas.set(id, { answer, exp: now() + CAP_TTL });
  const pick = () => CAP_COLORS[crypto.randomInt(CAP_COLORS.length)];
  const W = 220, H = 70;
  const noise = Array.from({ length: 8 }, () =>
    `<line x1="${crypto.randomInt(W)}" y1="${crypto.randomInt(H)}" x2="${crypto.randomInt(W)}" y2="${crypto.randomInt(H)}" stroke="${pick()}" stroke-width="2" opacity=".6"/>`).join('');
  const glyphs = [...answer].map((c, i) => {
    const x = 18 + i * 38 + crypto.randomInt(0, 6), y = 44 + crypto.randomInt(-6, 7), rot = crypto.randomInt(-25, 26);
    return `<text x="${x}" y="${y}" transform="rotate(${rot} ${x} ${y})" font-size="${crypto.randomInt(30, 37)}" font-family="monospace" font-weight="bold" fill="#e2e8f0">${c}</text>`;
  }).join('');
  const svg = `<svg xmlns="http://www.w3.org/2000/svg" width="${W}" height="${H}" viewBox="0 0 ${W} ${H}"><rect width="100%" height="100%" rx="10" fill="#0b1020"/>${noise}${glyphs}</svg>`;
  return { id, image: 'data:image/svg+xml;base64,' + Buffer.from(svg).toString('base64') };
}
// Single use: the captcha is deleted on the first check, whether the answer is right or wrong
function checkCaptcha(id, answer) {
  const key = String(id || '');
  const c = captchas.get(key);
  captchas.delete(key);
  return !!c && now() <= c.exp && String(answer || '').trim().toUpperCase() === c.answer;
}

/* ================= Visits & audit log ================= */
let uniqDay = { day: '', ips: new Set() };
function recordVisit(req) {
  const day = new Date().toISOString().slice(0, 10);
  if (uniqDay.day !== day) uniqDay = { day, ips: new Set() };
  uniqDay.ips.add(clientIp(req));
  db.stats.total = (db.stats.total || 0) + 1;
  db.stats.daily[day] = (db.stats.daily[day] || 0) + 1;
  saveDB();
}
function audit(action, target, ip) {
  db.audit.push({ t: now(), action, target, ip: ip || '' });
  if (db.audit.length > 500) db.audit.splice(0, db.audit.length - 500);
  saveDB();
}

/* ================= Accounts & sessions ================= */
const accState = u => !u ? 'deleted' : u.banned ? 'banned' : now() > u.expiresAt ? 'expired' : 'active';
// Login and register are case-insensitive, so "Ali" and "ali" are the same account
const findUser = name => {
  const n = String(name ?? '').trim();
  if (!n) return undefined;
  return db.users[n] || Object.values(db.users).find(u => u.username.toLowerCase() === n.toLowerCase());
};
const accServers = name => Object.values(db.servers).filter(s => s.owner === name).sort((a, b) => b.createdAt - a.createdAt);
const usedBytes = name => accServers(name).reduce((t, s) => t + (s.size || 0), 0);
const userView = u => ({
  username: u.username, created: u.created, expiresAt: u.expiresAt, days: u.days, spaceBytes: u.spaceBytes,
  ram: u.ram, cpu: u.cpu, banned: !!u.banned, state: accState(u), used: usedBytes(u.username), servers: accServers(u.username).length,
  regIp: u.regIp || '', lastIp: u.lastIp || '', lastLogin: u.lastLogin || 0,
});
function createUser(name, pw, days, gb, ram, cpu, ip = '') {
  db.users[name] = { username: name, hash: hashPass(pw), created: now(), days, expiresAt: now() + days * DAY,
    spaceBytes: Math.round(gb * GB), ram, cpu, banned: false, regIp: ip, lastIp: ip, lastLogin: 0 };
  saveDB();
}
function newSession(data) {
  const t = rnd(32);
  db.sessions[t] = { ...data, at: now() };
  saveDB();
  return t;
}
function authOf(req) {
  const token = (req.headers.authorization || '').replace(/^Bearer\s+/i, '');
  const s = token && db.sessions[token];
  if (!s) return null;
  if (now() - s.at > SESSION_TTL) { delete db.sessions[token]; saveDB(); return null; }
  return { ...s, token };
}
function deleteUser(name) {
  for (const s of accServers(name)) deleteServerFully(s);
  for (const [c, l] of Object.entries(db.links)) if (l.owner === name) delete db.links[c];
  for (const [t, s] of Object.entries(db.sessions)) if (s.user === name) delete db.sessions[t];
  delete db.users[name];
  saveDB();
}
function purgeExpired() {
  for (const u of Object.values(db.users)) if (accState(u) === 'expired') deleteUser(u.username);
  for (const [t, s] of Object.entries(db.sessions)) if (now() - s.at > SESSION_TTL) delete db.sessions[t];
  for (const m of [authHits, apiHits]) for (const [k, r] of m) if (now() > r.reset) m.delete(k);
  for (const [id, c] of captchas) if (now() > c.exp) captchas.delete(id);
  const cutoff = new Date(now() - 60 * DAY).toISOString().slice(0, 10);
  for (const d of Object.keys(db.stats.daily)) if (d < cutoff) delete db.stats.daily[d];
  saveDB();
}

/* ================= Sites & images: public state ================= */
function siteState(s) {
  const st = accState(db.users[s.owner]);
  if (st !== 'active') return st;
  return s.status === 'running' ? 'running' : 'stopped';
}
function serverView(s, full = false) {
  const u = db.users[s.owner];
  const v = {
    id: s.id, type: s.type, lang: s.lang || null, name: s.name, siteName: s.siteName || '', entry: s.entry || '',
    owner: s.owner, status: s.status, state: siteState(s), size: s.size || 0, views: s.views || 0, hits: s.hits || 0,
    createdAt: s.createdAt, stats: s.stats || { ram: 0, cpu: 0 }, image: s.image || '', via: s.via || 'panel',
    limits: u ? { ram: u.ram, cpu: u.cpu, spaceBytes: u.spaceBytes } : null,
    url: s.type === 'website' ? `/s/${s.id}/` : (s.type === 'bot' && s.lang === 'php') ? `/hook/${s.id}/` : null,
    images: (s.images || []).map(i => ({ alias: i.alias, name: i.name, size: i.size, views: i.views || 0, url: `/i/${i.alias}` })),
  };
  if (full) v.logs = (s.logs || []).slice(-200);
  return v;
}
function findImage(alias) {
  for (const s of Object.values(db.servers)) {
    const im = (s.images || []).find(i => i.alias === alias);
    if (im) return { s, im };
  }
  return null;
}

/* ================= Server building blocks (shared by the panel and the API) ================= */
function buildServer(u, b, via = 'panel', keyId = null) {
  const type = b.type;
  const name = String(b.name || '').trim().slice(0, 40);
  if (!TYPES.includes(type)) throw httpErr(400, 'نوع السيرفر غير صالح');
  if (!name) throw httpErr(400, 'اكتب اسم السيرفر');
  const lang = type === 'bot' ? String(b.lang || '') : null;
  if (type === 'bot' && !LANGS[lang]) throw httpErr(400, 'اختر لغة صالحة للبوت');
  if (accServers(u.username).length >= LIM.servers) throw httpErr(400, `الحد الأقصى ${LIM.servers} سيرفر`);
  const sid = 's' + rnd(8);
  const s = {
    id: sid, type, lang, name,
    siteName: type === 'website' ? (String(b.siteName || '').trim().slice(0, 60) || name) : '',
    owner: u.username, status: type === 'bot' ? 'stopped' : 'running', size: 0, views: 0, hits: 0, daily: {},
    logs: [], images: [], entry: type === 'website' ? 'index.html' : '', createdAt: now(), image: '',
    via, keyId,
  };
  fs.mkdirSync(srvDir(sid), { recursive: true });
  if (type === 'website') fs.writeFileSync(path.join(srvDir(sid), 'index.html'), '<!doctype html><meta charset="utf-8"><title>موقعي</title><h1>ارفع ملفات موقعك من لوحة السيرفر</h1>');
  db.servers[sid] = s;
  logLine(s, 'ok', via === 'api' ? 'تم إنشاء السيرفر عبر API' : 'تم إنشاء السيرفر');
  refreshSize(s);
  saveDB();
  return s;
}

function updateServer(s, b) {
  if (b.name !== undefined) {
    const n = String(b.name).trim().slice(0, 40);
    if (!n) throw httpErr(400, 'اسم السيرفر مطلوب');
    s.name = n;
  }
  if (b.siteName !== undefined && s.type === 'website') s.siteName = String(b.siteName).trim().slice(0, 60) || s.name;
  if (b.entry !== undefined && s.type === 'bot') {
    const rel = safeRel(b.entry);
    const full = rel && inDir(srvDir(s.id), rel);
    if (!full || !fs.existsSync(full) || !fs.statSync(full).isFile()) throw httpErr(400, 'الملف غير موجود');
    s.entry = rel;
  }
  if (b.image !== undefined) {
    const img = String(b.image || '');
    if (img && (!/^data:image\/(png|jpeg|gif|webp);base64,/.test(img) || img.length > LIM.avatar * 1.4)) throw httpErr(400, 'الصورة غير صالحة أو أكبر من 200KB');
    s.image = img;
  }
  logLine(s, 'info', 'تم تحديث الإعدادات');
}

function setPower(s, on) {
  if (s.type !== 'bot') throw httpErr(400, 'هذا النوع يعمل تلقائياً');
  if (on) {
    const err = startServer(s);
    if (err) throw httpErr(400, err);
  } else stopServer(s);
}

// Accepts either base64 (binary) or text content
const bufferOf = b => typeof b.base64 === 'string' ? Buffer.from(b.base64, 'base64') : Buffer.from(String(b.text ?? ''), 'utf8');

function checkWrite(s, u, rel, newSize) {
  const full = inDir(srvDir(s.id), rel);
  if (!full) throw httpErr(400, 'مسار غير صالح');
  if (fs.existsSync(full) && fs.statSync(full).isDirectory()) throw httpErr(400, 'يوجد مجلد بنفس الاسم');
  const exists = fs.existsSync(full);
  const old = exists ? fs.statSync(full).size : 0;
  const total = dirSize(srvDir(s.id)) - old + newSize;
  const cap = s.type === 'website' ? LIM.site : LIM.bot;
  if (total > cap) throw httpErr(400, 'حجم السيرفر أكبر من الحد المسموح');
  if (usedBytes(u.username) - (s.size || 0) + total > u.spaceBytes) throw httpErr(400, 'المساحة لا تكفي');
  if (!exists && listFiles(srvDir(s.id)).length >= LIM.files) throw httpErr(400, 'عدد الملفات تجاوز الحد');
  return full;
}
function saveFile(s, u, rel, buf) {
  const full = checkWrite(s, u, rel, buf.length);
  try { fs.mkdirSync(path.dirname(full), { recursive: true }); fs.writeFileSync(full, buf); }
  catch { throw httpErr(400, 'مسار غير صالح'); }
  refreshSize(s);
  if (s.type === 'bot' && !s.entry) s.entry = firstEntry(srvDir(s.id), s.lang);
  logLine(s, 'ok', `تم حفظ ${rel}`);
}
function removeFile(s, rel) {
  const full = inDir(srvDir(s.id), rel);
  if (!full || !fs.existsSync(full) || fs.statSync(full).isDirectory()) throw httpErr(404, 'الملف غير موجود');
  fs.rmSync(full, { force: true });
  refreshSize(s);
  if (s.type === 'bot' && s.entry === rel) s.entry = firstEntry(srvDir(s.id), s.lang);
  logLine(s, 'warn', `تم حذف ${rel}`);
}

function addImage(s, u, b) {
  const mt = /^data:(image\/(?:png|jpeg|gif|webp));base64,([A-Za-z0-9+/=\s]+)$/.exec(String(b.data || ''));
  if (!mt) throw httpErr(400, 'صيغة الصورة غير صالحة');
  const buf = Buffer.from(mt[2], 'base64');
  if (buf.length > LIM.img) throw httpErr(400, 'الصورة أكبر من 2 ميجابايت');
  if (usedBytes(u.username) - (s.size || 0) + buf.length > u.spaceBytes) throw httpErr(400, 'المساحة لا تكفي');
  let alias = String(b.alias || '').trim();
  if (alias && (!/^[A-Za-z0-9_-]{3,30}$/.test(alias) || findImage(alias))) throw httpErr(400, 'الرابط المخصص غير صالح أو مستخدم');
  if (!alias) do alias = rnd(4); while (findImage(alias));
  const file = alias + IMG_EXT[mt[1]];
  fs.writeFileSync(path.join(DATA, 'images', file), buf);
  s.images ||= [];
  s.images.push({ alias, file, name: String(b.name || 'image').slice(0, 80), size: buf.length, at: now(), views: 0 });
  refreshSize(s);
  logLine(s, 'ok', `تم رفع صورة: ${alias}`);
}
function removeImage(s, alias) {
  const i = (s.images || []).findIndex(im => im.alias === alias);
  if (i < 0) throw httpErr(404, 'الصورة غير موجودة');
  fs.rmSync(path.join(DATA, 'images', s.images[i].file), { force: true });
  s.images.splice(i, 1);
  refreshSize(s);
  logLine(s, 'warn', `تم حذف صورة: ${alias}`);
}

function deleteServerFully(s) {
  stopServer(s, true);
  for (const im of s.images || []) fs.rmSync(path.join(DATA, 'images', im.file), { force: true });
  fs.rmSync(srvDir(s.id), { recursive: true, force: true });
  delete db.servers[s.id];
}

/* ================= Processes (real bots) ================= */
const procs = new Map(); // serverId -> { child, port, lastTicks, lastAt, paused, stopping }
let portCursor = 20000;
const nextPort = () => (portCursor = portCursor >= 29999 ? 20000 : portCursor + 1);

function buildCommand(s) {
  const u = db.users[s.owner];
  const q = x => "'" + String(x).replace(/'/g, "'\\''") + "'";
  const guard = `ulimit -v ${u.ram * 1024} 2>/dev/null; exec nice -n 10 `;
  if (s.lang === 'py') return { cmd: guard + `python3 -u ${q(s.entry)}` };
  // node reserves a large virtual address space, so its RAM is enforced by the monitor instead of ulimit
  if (s.lang === 'js') return { cmd: `exec nice -n 10 node ${q(s.entry)}` };
  if (s.lang === 'php') { const port = nextPort(); return { port, cmd: guard + `php -S 127.0.0.1:${port} -t .` }; }
  // Compile every .java file in the folder tree, so the entry point may live in a subfolder
  const main = path.basename(s.entry, '.java');
  return { cmd: `rm -rf out && mkdir -p out && find . -name '*.java' -print0 | xargs -0 javac -d out && exec nice -n 10 java -Xmx${Math.floor(u.ram * 0.7)}m -cp out ${q(main)}` };
}

// Signals the whole process group, so helpers started by the bot (javac, child processes) get it too
function signalProc(p, sig) {
  try { process.kill(-p.child.pid, sig); }
  catch { try { p.child.kill(sig); } catch {} }
}

function startServer(s) {
  if (s.type !== 'bot') { s.status = 'running'; saveDB(); return null; }
  if (procs.has(s.id)) return null;
  const dir = srvDir(s.id);
  const entryPath = s.entry ? inDir(dir, s.entry) : null;
  if (!entryPath || !fs.existsSync(entryPath)) return 'لا يوجد ملف رئيسي. ارفع الملفات أولاً';
  const u = db.users[s.owner];
  if (!u || accState(u) !== 'active') return 'الحساب غير نشط';
  const spec = buildCommand(s);
  const child = spawn('/bin/sh', ['-c', spec.cmd], {
    cwd: dir, env: { PATH: process.env.PATH, HOME: dir, LANG: 'C.UTF-8' },
    stdio: ['ignore', 'pipe', 'pipe'], detached: true,
  });
  if (!child.pid) return 'تعذر بدء البوت على الخادم';
  const p = { child, port: spec.port || null, lastTicks: 0, lastAt: 0, paused: false, stopping: false };
  procs.set(s.id, p);
  s.status = 'running';
  s.pid = child.pid;
  logLine(s, 'ok', `تشغيل ${LANGS[s.lang].name} — ${s.entry}`);
  const pipe = (stream, type) => {
    const dec = new StringDecoder('utf8');
    let buf = '';
    stream.on('data', d => {
      buf += dec.write(d);
      let i;
      while ((i = buf.indexOf('\n')) >= 0) { logLine(s, type, buf.slice(0, i)); buf = buf.slice(i + 1); }
      if (buf.length > 4000) { logLine(s, type, buf); buf = ''; }
    });
  };
  pipe(child.stdout, 'info');
  pipe(child.stderr, 'err');
  child.on('exit', (code, signal) => {
    if (procs.get(s.id) === p) procs.delete(s.id);
    s.pid = null;
    if (!p.stopping) s.status = 'stopped';
    logLine(s, 'warn', `توقف البوت (code ${code ?? signal})`);
  });
  child.on('error', e => logLine(s, 'err', e.message));
  saveDB();
  return null;
}

function stopServer(s, silent = false) {
  const p = procs.get(s.id);
  if (p) {
    p.stopping = true;
    procs.delete(s.id);
    signalProc(p, 'SIGCONT');  // wake it first in case the CPU throttle paused it
    signalProc(p, 'SIGTERM');
    if (p.child.exitCode === null && p.child.signalCode === null) {
      const force = setTimeout(() => signalProc(p, 'SIGKILL'), 5000);
      p.child.once('exit', () => clearTimeout(force));
    }
  }
  s.status = 'stopped';
  s.pid = null;
  if (!silent) logLine(s, 'warn', 'تم الإيقاف');
  saveDB();
}

/* Monitor: real RSS from /proc enforces RAM; CPU above quota is throttled with SIGSTOP/SIGCONT */
function sampleProcs() {
  for (const [sid, p] of procs) {
    const s = db.servers[sid];
    const u = s && db.users[s.owner];
    if (!s || !u) { procs.delete(sid); signalProc(p, 'SIGKILL'); continue; }
    let rss = 0, ticks = 0;
    try {
      const m = /VmRSS:\s+(\d+)/.exec(fs.readFileSync(`/proc/${p.child.pid}/status`, 'utf8'));
      rss = m ? Number(m[1]) / 1024 : 0;
      const f = fs.readFileSync(`/proc/${p.child.pid}/stat`, 'utf8').split(') ')[1].split(' ');
      ticks = Number(f[11]) + Number(f[12]);
    } catch { continue; } // process already exited; the exit handler updates its state
    const t = now();
    const pct = p.lastAt ? ((ticks - p.lastTicks) / CLK) / ((t - p.lastAt) / 1000) * 100 : 0;
    p.lastTicks = ticks;
    p.lastAt = t;
    s.stats = { ram: Math.round(rss), cpu: Math.round(pct) };
    if (rss > u.ram) {
      logLine(s, 'err', `تجاوز حد الرام (${Math.round(rss)} / ${u.ram} MB) فتم إيقاف البوت`);
      stopServer(s, true);
      continue;
    }
    if (pct > u.cpu && !p.paused) {
      p.paused = true;
      signalProc(p, 'SIGSTOP');
      setTimeout(() => { p.paused = false; signalProc(p, 'SIGCONT'); }, 1000);
    }
  }
}

/* ================= Zip (uses the system unzip) ================= */
const runCmd = (cmd, args) => new Promise((resolve, reject) => {
  execFile(cmd, args, { timeout: 60000, maxBuffer: 8 * MB }, (e, so, se) => {
    if (!e) return resolve(so);
    if (e.code === 'ENOENT') return reject(httpErr(500, 'unzip غير مثبت على الخادم'));
    reject(httpErr(400, 'الملف المرفوع ليس zip صالحاً'));
  });
});

// Reads the total uncompressed size from the archive index before extracting anything (zip-bomb guard)
async function zipDeclaredSize(zipPath) {
  const out = await runCmd('unzip', ['-l', zipPath]);
  let total = 0;
  for (const m of out.matchAll(/^\s*(\d+)\s+(\d+)\s+files?\s*$/gm)) total = Number(m[1]);
  return total;
}

/* Extracts into a temp folder first, checks size and links, then copies over the server folder */
async function extractZip(s, base64) {
  const buf = Buffer.from(base64, 'base64');
  if (!buf.length) throw httpErr(400, 'الملف فارغ');
  if (buf.length > LIM.bot) throw httpErr(400, 'ملف zip أكبر من 20 ميجابايت');
  const cap = s.type === 'website' ? LIM.site : LIM.bot;
  const tmpZip = path.join(DATA, 'tmp', rnd(8) + '.zip');
  const tmpOut = path.join(DATA, 'tmp', rnd(8));
  fs.writeFileSync(tmpZip, buf);
  fs.mkdirSync(tmpOut, { recursive: true });
  try {
    if ((await zipDeclaredSize(tmpZip)) > cap) throw httpErr(400, 'محتوى zip أكبر من الحد المسموح');
    await runCmd('unzip', ['-o', '-q', tmpZip, '-d', tmpOut]);
    // A symlink inside the archive could point at host files (db.json, other servers), so it is rejected
    if (hasSymlink(tmpOut)) throw httpErr(400, 'الأرشيف يحتوي على روابط رمزية غير مسموحة');
    const size = dirSize(tmpOut);
    if (size > cap) throw httpErr(400, 'محتوى zip أكبر من الحد المسموح');
    const used = usedBytes(s.owner) - (s.size || 0) + size;
    if (used > db.users[s.owner].spaceBytes) throw httpErr(400, 'المساحة لا تكفي لهذا الملف');
    try { fs.cpSync(tmpOut, srvDir(s.id), { recursive: true }); }
    catch { throw httpErr(400, 'تعارض في أسماء الملفات أو المجلدات داخل الأرشيف'); }
  } finally {
    fs.rmSync(tmpZip, { force: true });
    fs.rmSync(tmpOut, { recursive: true, force: true });
  }
}
async function unpackZip(s, base64) {
  await extractZip(s, base64);
  refreshSize(s);
  if (s.type === 'bot' && (!s.entry || !fs.existsSync(path.join(srvDir(s.id), s.entry)))) s.entry = firstEntry(srvDir(s.id), s.lang);
  if (s.type === 'website' && !fs.existsSync(path.join(srvDir(s.id), 'index.html'))) logLine(s, 'warn', 'لم يتم العثور على index.html في الأرشيف');
  logLine(s, 'ok', 'تم فك ضغط الأرشيف');
}

/* ================= Public routes: sites, images, webhooks, short links ================= */
// Streams a file. Errors are handled here: an unhandled stream error would crash the whole server
function pipeFile(res, full, headers) {
  const stream = fs.createReadStream(full);
  stream.once('open', () => { res.writeHead(200, headers); stream.pipe(res); });
  stream.on('error', () => { if (!res.headersSent) text(res, 404, 'الملف غير موجود'); else res.destroy(); });
  res.on('close', () => stream.destroy());
}

function serveSite(req, res, url) {
  const x = url.pathname.match(/^\/s\/(\w+)(\/.*)?$/);
  const s = x && db.servers[x[1]];
  if (!s || s.type !== 'website' || siteState(s) !== 'running') return text(res, 404, 'الموقع غير متاح');
  let decoded;
  try { decoded = decodeURIComponent(x[2] || '/'); }
  catch { return text(res, 400, 'مسار غير صالح'); }
  const rel = decoded === '/' ? '' : safeRel(decoded);
  if (rel === null) return text(res, 400, 'مسار غير صالح');
  const dir = srvDir(s.id);
  let full = rel ? inDir(dir, rel) : path.join(dir, 'index.html');
  if (full && fs.existsSync(full) && fs.statSync(full).isDirectory()) full = path.join(full, 'index.html');
  if (!full || !fs.existsSync(full) || fs.statSync(full).isDirectory()) return text(res, 404, 'الملف غير موجود');
  if (!rel) { s.views = (s.views || 0) + 1; saveDB(); }
  pipeFile(res, full, {
    'Content-Type': mimeOf(full),
    // Sandboxed origin: the hosted page cannot read the platform's localStorage or API token
    'Content-Security-Policy': 'sandbox allow-scripts allow-forms allow-popups allow-modals',
    'X-Content-Type-Options': 'nosniff',
    'Cache-Control': 'no-cache',
  });
}

function serveImage(res, url) {
  const alias = url.pathname.slice(3);
  const f = findImage(alias);
  if (!f || accState(db.users[f.s.owner]) !== 'active') return text(res, 404, 'الصورة غير موجودة');
  const full = path.join(DATA, 'images', f.im.file);
  if (!fs.existsSync(full)) return text(res, 404, 'الصورة غير موجودة');
  f.im.views = (f.im.views || 0) + 1;
  saveDB();
  pipeFile(res, full, { 'Content-Type': mimeOf(full), 'Cache-Control': 'public, max-age=3600', 'X-Content-Type-Options': 'nosniff' });
}

/* PHP webhook: forwards the request to the PHP built-in server running this bot */
function proxyHook(req, res, url) {
  const x = url.pathname.match(/^\/hook\/(\w+)(\/.*)?$/);
  const s = x && db.servers[x[1]];
  if (!s || s.type !== 'bot' || s.lang !== 'php') return text(res, 404, 'غير موجود');
  const sub = x[2] || '/';
  // The PHP dev server would also hand out raw files (tokens, configs), so only PHP entry points are forwarded
  if (sub !== '/' && !sub.toLowerCase().endsWith('.php')) return text(res, 404, 'غير موجود');
  const p = procs.get(s.id);
  if (!p || !p.port || siteState(s) !== 'running') return text(res, 503, 'البوت متوقف');
  s.hits = (s.hits || 0) + 1;
  logLine(s, 'info', `${req.method} ${url.pathname}`);
  const up = http.request({
    host: '127.0.0.1', port: p.port, path: sub + url.search, method: req.method,
    headers: { ...req.headers, host: '127.0.0.1:' + p.port },
  }, r => { res.writeHead(r.statusCode, r.headers); r.pipe(res); });
  up.on('error', () => { if (!res.headersSent) text(res, 502, 'البوت لا يستجيب'); else res.destroy(); });
  req.pipe(up);
}

function redirectShort(res, url) {
  const code = url.pathname.slice(3);
  const l = db.links[code];
  if (!l) return text(res, 404, 'الرابط غير موجود');
  l.clicks = (l.clicks || 0) + 1;
  saveDB();
  res.writeHead(302, { Location: l.url });
  res.end();
}

function serveStatic(req, res, pathname) {
  if (req.method !== 'GET' && req.method !== 'HEAD') return text(res, 405, 'method not allowed');
  let rel;
  try { rel = decodeURIComponent(pathname); } catch { return text(res, 400, 'bad request'); }
  if (rel === '/' || rel === '') rel = '/index.html';
  const full = inDir(PUBLIC, rel.replace(/^\/+/, ''));
  if (!full) return text(res, 403, 'forbidden');
  fs.readFile(full, (err, data) => {
    if (err) return text(res, 404, 'not found');
    res.writeHead(200, { 'Content-Type': mimeOf(full), 'X-Content-Type-Options': 'nosniff', 'Cache-Control': 'no-cache' });
    res.end(req.method === 'HEAD' ? undefined : data);
  });
}

/* ================= Panel API (/api) ================= */
async function api(req, res, url) {
  const m = req.method;
  const p = url.pathname.slice(4).replace(/\/+$/, '') || '/';
  const b = await readBody(req);

  if (m === 'GET' && p === '/captcha') return send(res, 200, newCaptcha());
  if (m === 'GET' && p === '/public') return send(res, 200, { platformName: db.config.platformName, broadcast: db.config.broadcast, free: FREE });

  if (m === 'POST' && p === '/register') {
    if (authLimited(req)) return send(res, 429, { error: 'محاولات كثيرة، حاول بعد 15 دقيقة' });
    if (!checkCaptcha(b.captchaId, b.captcha)) return send(res, 400, { error: 'الكابتشا غير صحيحة، جرّب رمزاً جديداً' });
    const u = String(b.username || '').trim(), pw = String(b.password || '');
    if (!validUser(u)) return send(res, 400, { error: 'اليوزر: من 3 إلى 20 حرفاً إنجليزياً أو أرقام أو _ . -' });
    if (!validPass(pw)) return send(res, 400, { error: 'كلمة المرور 4 أحرف على الأقل وبدون عربي' });
    if (findUser(u)) return send(res, 409, { error: 'اليوزر موجود بالفعل' });
    createUser(u, pw, FREE.days, FREE.gb, FREE.ram, FREE.cpu, clientIp(req));
    return send(res, 200, { token: newSession({ user: u }), admin: false });
  }
  if (m === 'POST' && p === '/login') {
    if (authLimited(req)) return send(res, 429, { error: 'محاولات كثيرة، حاول بعد 15 دقيقة' });
    if (!checkCaptcha(b.captchaId, b.captcha)) return send(res, 400, { error: 'الكابتشا غير صحيحة، جرّب رمزاً جديداً' });
    const u = findUser(b.username);
    if (!u || !checkPass(String(b.password || ''), u.hash)) return send(res, 401, { error: 'بيانات الدخول غير صحيحة' });
    if (accState(u) !== 'active') return send(res, 403, { error: accState(u) === 'banned' ? 'هذا الحساب محظور' : 'انتهت مدة الحساب' });
    u.lastIp = clientIp(req);
    u.lastLogin = now();
    saveDB();
    return send(res, 200, { token: newSession({ user: u.username }), admin: false });
  }
  if (m === 'POST' && p === '/admin/login') {
    if (authLimited(req)) return send(res, 429, { error: 'محاولات كثيرة، حاول بعد 15 دقيقة' });
    if (!checkCaptcha(b.captchaId, b.captcha)) return send(res, 400, { error: 'الكابتشا غير صحيحة، جرّب رمزاً جديداً' });
    if (!checkPass(String(b.password || ''), db.config.adminHash)) return send(res, 401, { error: 'كلمة مرور الأدمن غير صحيحة' });
    return send(res, 200, { token: newSession({ admin: true }), admin: true });
  }

  const sess = authOf(req);
  if (!sess) return send(res, 401, { error: 'سجل الدخول أولاً' });
  if (m === 'POST' && p === '/logout') { delete db.sessions[sess.token]; saveDB(); return send(res, 200, { ok: true }); }

  if (p === '/admin' || p.startsWith('/admin/')) {
    if (!sess.admin) return send(res, 403, { error: 'هذه الصفحة للأدمن فقط' });
    return adminApi(res, m, p.slice(6) || '/', b, clientIp(req));
  }
  if (sess.admin) return send(res, 403, { error: 'حساب الأدمن يستخدم قسم الأدمن فقط' });

  const u = db.users[sess.user];
  if (!u || accState(u) !== 'active') {
    delete db.sessions[sess.token]; saveDB();
    return send(res, 403, { error: !u ? 'الحساب غير موجود' : accState(u) === 'banned' ? 'تم حظر حسابك' : 'انتهت مدة حسابك' });
  }
  return userApi(res, m, p, b, u, url);
}

async function userApi(res, m, p, b, u, url) {
  if (m === 'GET' && p === '/me') return send(res, 200, userView(u));
  if (m === 'GET' && p === '/servers') return send(res, 200, accServers(u.username).map(s => serverView(s)));
  if (m === 'POST' && p === '/servers') return send(res, 200, serverView(buildServer(u, b), true));

  if (m === 'GET' && p === '/links') {
    return send(res, 200, Object.entries(db.links).filter(([, l]) => l.owner === u.username)
      .map(([c, l]) => ({ code: c, short: `/r/${c}`, target: l.url, clicks: l.clicks || 0, at: l.at })));
  }
  if (m === 'POST' && p === '/links') {
    let href;
    try { const x = new URL(String(b.url || '')); if (!['http:', 'https:'].includes(x.protocol)) throw 0; href = x.href; }
    catch { return send(res, 400, { error: 'اكتب رابطاً صحيحاً يبدأ بـ http أو https' }); }
    if (href.length > 2000) return send(res, 400, { error: 'الرابط طويل جداً' });
    let code = String(b.alias || '').trim();
    if (code) {
      if (!/^[A-Za-z0-9_-]{3,30}$/.test(code) || db.links[code]) return send(res, 400, { error: 'الاسم المخصص غير صالح أو مستخدم' });
    } else { do code = rnd(3); while (db.links[code]); }
    db.links[code] = { url: href, owner: u.username, clicks: 0, at: now() };
    saveDB();
    return send(res, 200, { code, short: `/r/${code}` });
  }
  let x = p.match(/^\/links\/(\w[\w-]*)$/);
  if (x && m === 'DELETE') {
    const l = db.links[x[1]];
    if (!l || l.owner !== u.username) return send(res, 404, { error: 'الرابط غير موجود' });
    delete db.links[x[1]]; saveDB();
    return send(res, 200, { ok: true });
  }

  x = p.match(/^\/servers\/(\w+)(\/.*)?$/);
  if (x) {
    const s = db.servers[x[1]];
    if (!s || s.owner !== u.username) return send(res, 404, { error: 'السيرفر غير موجود' });
    return serverApi(res, m, x[2] || '', b, s, u, url);
  }
  send(res, 404, { error: 'غير موجود' });
}

async function serverApi(res, m, sub, b, s, u, url) {
  if (m === 'GET' && sub === '') return send(res, 200, serverView(s, true));
  if (m === 'DELETE' && sub === '') { deleteServerFully(s); saveDB(); return send(res, 200, { ok: true }); }
  if (m === 'PATCH' && sub === '') { updateServer(s, b); return send(res, 200, serverView(s, true)); }
  if (m === 'POST' && sub === '/power') { setPower(s, !!b.on); return send(res, 200, serverView(s, true)); }

  if (s.type === 'photo') {
    if (m === 'POST' && sub === '/images') { addImage(s, u, b); return send(res, 200, serverView(s, true)); }
    const x = sub.match(/^\/images\/(\w[\w-]*)$/);
    if (m === 'DELETE' && x) { removeImage(s, x[1]); return send(res, 200, serverView(s, true)); }
    return send(res, 404, { error: 'غير موجود' });
  }

  /* website & bot: file management */
  if (m === 'GET' && sub === '/files') return send(res, 200, { files: listFiles(srvDir(s.id)) });

  if (m === 'GET' && sub === '/file') {
    const rel = safeRel(url.searchParams.get('path'));
    const full = rel && inDir(srvDir(s.id), rel);
    if (!full || !fs.existsSync(full) || fs.statSync(full).isDirectory()) return send(res, 404, { error: 'الملف غير موجود' });
    if (fs.statSync(full).size > MB) return send(res, 400, { error: 'الملف أكبر من 1 ميجابايت للتعديل' });
    return send(res, 200, { path: rel, text: fs.readFileSync(full, 'utf8') });
  }

  if (m === 'POST' && sub === '/file') {
    const rel = safeRel(b.path);
    if (!rel) return send(res, 400, { error: 'اسم الملف غير صالح' });
    saveFile(s, u, rel, bufferOf(b));
    return send(res, 200, serverView(s, true));
  }

  if (m === 'DELETE' && sub === '/file') {
    const rel = safeRel(url.searchParams.get('path'));
    if (!rel) return send(res, 400, { error: 'اسم الملف غير صالح' });
    removeFile(s, rel);
    return send(res, 200, serverView(s, true));
  }

  if (m === 'POST' && sub === '/zip') {
    await unpackZip(s, String(b.data || ''));
    return send(res, 200, serverView(s, true));
  }

  send(res, 404, { error: 'غير موجود' });
}

/* ================= Admin API ================= */
function adminApi(res, m, p, b, ip = '') {
  if (m === 'GET' && p === '/stats') {
    const users = Object.values(db.users), srvs = Object.values(db.servers);
    const today = new Date().toISOString().slice(0, 10);
    return send(res, 200, {
      users: users.length,
      activeUsers: users.filter(u => accState(u) === 'active').length,
      bannedUsers: users.filter(u => u.banned).length,
      newToday: users.filter(u => new Date(u.created).toISOString().slice(0, 10) === today).length,
      servers: srvs.length,
      running: srvs.filter(s => s.status === 'running').length,
      byType: { website: srvs.filter(s => s.type === 'website').length, bot: srvs.filter(s => s.type === 'bot').length, photo: srvs.filter(s => s.type === 'photo').length },
      storage: srvs.reduce((t, s) => t + (s.size || 0), 0),
      views: srvs.reduce((t, s) => t + (s.views || 0), 0),
      allocRam: users.reduce((t, u) => t + u.ram, 0),
      allocCpu: users.reduce((t, u) => t + u.cpu, 0),
      processes: procs.size,
      apiKeys: Object.keys(db.apiKeys).length,
    });
  }

  if (m === 'GET' && p === '/visits') {
    const today = new Date().toISOString().slice(0, 10);
    const days = [];
    for (let i = 13; i >= 0; i--) {
      const d = new Date(now() - i * DAY).toISOString().slice(0, 10);
      days.push({ day: d, visits: db.stats.daily[d] || 0 });
    }
    return send(res, 200, {
      total: db.stats.total || 0,
      today: db.stats.daily[today] || 0,
      uniqueToday: uniqDay.day === today ? uniqDay.ips.size : 0,
      days,
    });
  }
  if (m === 'GET' && p === '/audit') return send(res, 200, db.audit.slice(-100).reverse());
  if (m === 'GET' && p === '/users') return send(res, 200, Object.values(db.users).map(userView));

  if (m === 'POST' && p === '/users') {
    const name = String(b.username || '').trim(), pw = String(b.password || '');
    const days = Math.floor(Number(b.days)), gb = Number(b.gb), ram = Math.floor(Number(b.ram)), cpu = Math.floor(Number(b.cpu));
    if (!validUser(name)) return send(res, 400, { error: 'اليوزر: 3 إلى 20 حرفاً إنجليزياً أو أرقام أو _ . -' });
    if (!validPass(pw)) return send(res, 400, { error: 'كلمة المرور 4 أحرف على الأقل وبدون عربي' });
    if (!(days >= 1 && days <= 3650)) return send(res, 400, { error: 'الأيام بين 1 و 3650' });
    if (!(gb >= 0.1 && gb <= 1000)) return send(res, 400, { error: 'المساحة بين 0.1 و 1000 جيجا' });
    if (!(ram >= 64 && ram <= 16384)) return send(res, 400, { error: 'الرام بين 64 و 16384 MB' });
    if (!(cpu >= 5 && cpu <= 100)) return send(res, 400, { error: 'المعالج بين 5% و 100%' });
    if (findUser(name)) return send(res, 409, { error: 'اليوزر موجود بالفعل' });
    createUser(name, pw, days, gb, ram, cpu);
    return send(res, 200, userView(db.users[name]));
  }

  const la = p.match(/^\/users\/([\w.-]+)\/login-as$/);
  if (la && m === 'POST') {
    const target = db.users[la[1]];
    if (!target) return send(res, 404, { error: 'الحساب غير موجود' });
    if (accState(target) !== 'active') return send(res, 400, { error: 'الحساب غير نشط' });
    audit('login-as', target.username, ip);
    return send(res, 200, { token: newSession({ user: target.username }), username: target.username });
  }

  let x = p.match(/^\/users\/([\w.-]+)$/);
  if (x) {
    const u = db.users[x[1]];
    if (!u) return send(res, 404, { error: 'الحساب غير موجود' });
    if (m === 'DELETE') { deleteUser(u.username); audit('delete', u.username, ip); return send(res, 200, { ok: true }); }
    if (m === 'PATCH') {
      if (b.ram !== undefined) { const v = Math.floor(Number(b.ram)); if (!(v >= 64 && v <= 16384)) return send(res, 400, { error: 'الرام بين 64 و 16384' }); u.ram = v; }
      if (b.cpu !== undefined) { const v = Math.floor(Number(b.cpu)); if (!(v >= 5 && v <= 100)) return send(res, 400, { error: 'المعالج بين 5 و 100' }); u.cpu = v; }
      if (b.days !== undefined) {
        const d = Math.floor(Number(b.days));
        if (!(d >= 1 && d <= 3650)) return send(res, 400, { error: 'الأيام بين 1 و 3650' });
        u.expiresAt = Math.max(now(), u.expiresAt) + d * DAY;
        u.days = (u.days || 0) + d;
      }
      if (b.gb !== undefined) {
        const g = Number(b.gb);
        if (!(g >= 0.1 && g <= 1000)) return send(res, 400, { error: 'المساحة بين 0.1 و 1000 جيجا' });
        u.spaceBytes = Math.round(g * GB);
      }
      if (b.banned !== undefined) u.banned = !!b.banned;
      audit('edit', u.username, ip);
      if (b.password) { if (!validPass(String(b.password))) return send(res, 400, { error: 'كلمة المرور غير صالحة' }); u.hash = hashPass(String(b.password)); }
      saveDB();
      return send(res, 200, userView(u));
    }
  }

  if (m === 'GET' && p === '/servers') return send(res, 200, Object.values(db.servers).sort((a, b) => b.createdAt - a.createdAt).map(s => serverView(s)));

  x = p.match(/^\/servers\/(\w+)(\/power)?$/);
  if (x) {
    const s = db.servers[x[1]];
    if (!s) return send(res, 404, { error: 'السيرفر غير موجود' });
    if (m === 'DELETE' && !x[2]) { deleteServerFully(s); saveDB(); return send(res, 200, { ok: true }); }
    if (m === 'POST' && x[2]) { setPower(s, !!b.on); return send(res, 200, serverView(s)); }
  }

  if (m === 'PATCH' && p === '/config') {
    if (b.platformName !== undefined) {
      const n = String(b.platformName).trim().slice(0, 30);
      if (!n) return send(res, 400, { error: 'اسم المنصة مطلوب' });
      db.config.platformName = n;
    }
    if (b.adminPassword) {
      if (String(b.adminPassword).length < 6) return send(res, 400, { error: 'كلمة مرور الأدمن 6 أحرف على الأقل' });
      db.config.adminHash = hashPass(String(b.adminPassword));
      // Changing the admin password signs out every admin session
      for (const [t, s] of Object.entries(db.sessions)) if (s.admin) delete db.sessions[t];
    }
    if (b.broadcast !== undefined) {
      const t = String(b.broadcast || '').trim();
      db.config.broadcast = t ? { id: now(), text: t.slice(0, 300) } : null;
    }
    saveDB();
    return send(res, 200, { platformName: db.config.platformName, broadcast: db.config.broadcast });
  }

  /* API keys: the key gives an external bot access to create servers and manage the ones it created */
  if (m === 'GET' && p === '/api-keys') return send(res, 200, Object.values(db.apiKeys).sort((a, b) => b.created - a.created).map(keyView));

  if (m === 'POST' && p === '/api-keys') {
    const name = String(b.name || '').trim().slice(0, 40);
    if (!name) return send(res, 400, { error: 'اكتب اسماً للمفتاح' });
    const scopes = [...new Set((Array.isArray(b.scopes) ? b.scopes : []).filter(s => KEY_SCOPES.includes(s)))];
    if (!scopes.length) return send(res, 400, { error: 'اختر صلاحية واحدة على الأقل' });
    const token = 'ico_' + rnd(24);
    const id = rnd(6);
    db.apiKeys[id] = { id, name, scopes, prefix: token.slice(0, 12), hash: sha256(token), created: now(), lastUsed: 0 };
    saveDB();
    // The full token is returned only here; the server keeps just its hash
    return send(res, 200, { ...keyView(db.apiKeys[id]), token });
  }

  x = p.match(/^\/api-keys\/(\w+)$/);
  if (x && m === 'DELETE') {
    if (!db.apiKeys[x[1]]) return send(res, 404, { error: 'المفتاح غير موجود' });
    delete db.apiKeys[x[1]];
    saveDB();
    return send(res, 200, { ok: true });
  }

  send(res, 404, { error: 'غير موجود' });
}

/* ================= Public API v1 (API keys) ================= */
const keyView = k => ({ id: k.id, name: k.name, scopes: k.scopes, prefix: k.prefix, created: k.created, lastUsed: k.lastUsed || null });

function keyFromRequest(req) {
  const raw = String(req.headers['x-api-key'] || (req.headers.authorization || '').replace(/^Bearer\s+/i, '')).trim();
  if (!raw) return null;
  const h = sha256(raw);
  return Object.values(db.apiKeys).find(k => k.hash === h) || null;
}

async function apiV1(req, res, url) {
  const m = req.method;
  const p = url.pathname.slice(7).replace(/\/+$/, '') || '/';
  const b = await readBody(req);
  const key = keyFromRequest(req);
  if (!key) return send(res, 401, { error: 'مفتاح API غير صالح أو مفقود (أرسله في Authorization: Bearer)' });
  if (hitBucket(apiHits, key.id, API_MAX, API_WINDOW)) return send(res, 429, { error: 'طلبات كثيرة، حاول بعد دقيقة' });
  key.lastUsed = now();
  saveDB();
  const need = scope => { if (!key.scopes.includes(scope)) throw httpErr(403, `هذا المفتاح لا يملك صلاحية "${scope}"`); };
  // A key can only touch servers it created itself
  const own = id => {
    const s = db.servers[id];
    if (!s || s.keyId !== key.id) throw httpErr(404, 'السيرفر غير موجود');
    return s;
  };

  if (m === 'GET' && p === '/me') return send(res, 200, keyView(key));

  if (m === 'GET' && p === '/servers') {
    return send(res, 200, Object.values(db.servers).filter(s => s.keyId === key.id).sort((a, b) => b.createdAt - a.createdAt).map(s => serverView(s)));
  }

  if (m === 'POST' && p === '/servers') {
    need('create');
    const u = findUser(b.owner);
    if (!u) throw httpErr(404, 'الحساب غير موجود');
    if (accState(u) !== 'active') throw httpErr(403, 'الحساب غير نشط');
    const s = buildServer(u, b, 'api', key.id);
    try {
      for (const f of Array.isArray(b.files) ? b.files : []) {
        const rel = safeRel(f?.path);
        if (!rel) throw httpErr(400, 'اسم الملف غير صالح');
        saveFile(s, u, rel, bufferOf(f));
      }
      if (b.start && s.type === 'bot') setPower(s, true);
    } catch (e) {
      // Creation is all-or-nothing: a failed file or start removes the half-built server
      deleteServerFully(s);
      saveDB();
      throw e;
    }
    return send(res, 200, serverView(s, true));
  }

  const sm = p.match(/^\/servers\/(\w+)(\/.*)?$/);
  if (sm) {
    const s = own(sm[1]);
    const sub = sm[2] || '';
    if (m === 'GET' && sub === '') return send(res, 200, serverView(s, true));
    need('manage');
    const u = db.users[s.owner];
    if (!u) throw httpErr(404, 'الحساب غير موجود');
    if (m === 'DELETE' && sub === '') { deleteServerFully(s); saveDB(); return send(res, 200, { ok: true }); }
    if (m === 'PATCH' && sub === '') { updateServer(s, b); return send(res, 200, serverView(s, true)); }
    if (m === 'POST' && sub === '/power') { setPower(s, !!b.on); return send(res, 200, serverView(s, true)); }
    if (m === 'GET' && sub === '/files') return send(res, 200, { files: listFiles(srvDir(s.id)) });
    if (m === 'POST' && sub === '/files') {
      const rel = safeRel(b.path);
      if (!rel) throw httpErr(400, 'اسم الملف غير صالح');
      saveFile(s, u, rel, bufferOf(b));
      return send(res, 200, serverView(s, true));
    }
    if (m === 'DELETE' && sub === '/files') {
      const rel = safeRel(url.searchParams.get('path'));
      if (!rel) throw httpErr(400, 'اسم الملف غير صالح');
      removeFile(s, rel);
      return send(res, 200, serverView(s, true));
    }
    if (m === 'POST' && sub === '/zip') { await unpackZip(s, String(b.data || '')); return send(res, 200, serverView(s, true)); }
    if (m === 'POST' && sub === '/images' && s.type === 'photo') { addImage(s, u, b); return send(res, 200, serverView(s, true)); }
    const im = sub.match(/^\/images\/(\w[\w-]*)$/);
    if (m === 'DELETE' && im && s.type === 'photo') { removeImage(s, im[1]); return send(res, 200, serverView(s, true)); }
  }

  send(res, 404, { error: 'مسار غير موجود' });
}

/* ================= Router ================= */
const server = http.createServer(async (req, res) => {
  try {
    const url = new URL(req.url, 'http://localhost');
    const pn = url.pathname;
    // Platform pages can't be framed (clickjacking). User sites and images are excluded on purpose
    if (!pn.startsWith('/s/') && !pn.startsWith('/i/')) {
      res.setHeader('X-Frame-Options', 'DENY');
      res.setHeader('Referrer-Policy', 'same-origin');
      res.setHeader('X-Content-Type-Options', 'nosniff');
    }
    if (req.method === 'GET' && (pn === '/' || pn === '/index.html')) recordVisit(req);
    if (pn === '/api/v1' || pn.startsWith('/api/v1/')) return await apiV1(req, res, url);
    if (pn.startsWith('/api/')) return await api(req, res, url);
    if (pn.startsWith('/s/')) return serveSite(req, res, url);
    if (pn.startsWith('/i/')) return serveImage(res, url);
    if (pn.startsWith('/hook/')) return proxyHook(req, res, url);
    if (pn.startsWith('/r/')) return redirectShort(res, url);
    return serveStatic(req, res, pn);
  } catch (e) {
    if (res.headersSent) return res.end();
    if (!e.status) console.error(e);
    send(res, e.status || 500, { error: e.status ? e.message : 'خطأ داخلي في الخادم' });
  }
});

/* ================= Boot ================= */
function checkTools() {
  for (const t of ['python3', 'node', 'php', 'javac', 'java', 'unzip']) {
    try { execFileSync('/bin/sh', ['-c', `command -v ${t}`], { stdio: 'ignore' }); }
    catch { console.warn(`[تحذير] الأداة غير مثبتة: ${t} (البوتات المرتبطة بها لن تعمل)`); }
  }
}

function setupAdmin() {
  if (process.env.ADMIN_PASSWORD) {
    if (process.env.ADMIN_PASSWORD.length < 6) { console.error('[admin] ADMIN_PASSWORD يجب أن تكون 6 أحرف على الأقل'); process.exit(1); }
    if (!checkPass(process.env.ADMIN_PASSWORD, db.config.adminHash)) {
      db.config.adminHash = hashPass(process.env.ADMIN_PASSWORD);
      writeDB();
      console.log('[admin] تم تطبيق كلمة مرور الأدمن من ADMIN_PASSWORD');
    }
  } else if (!db.config.adminHash) {
    // First run with no password set: generate one, print it once, and store only its hash
    const pw = crypto.randomBytes(9).toString('base64url');
    db.config.adminHash = hashPass(pw);
    writeDB();
    console.log('============================================================');
    console.log(`[admin] أول تشغيل. كلمة مرور الأدمن: ${pw}`);
    console.log('[admin] غيّرها من لوحة الأدمن > الإعدادات، أو شغّل الخادم بـ ADMIN_PASSWORD');
    console.log('============================================================');
  }
}

setupAdmin();
for (const s of Object.values(db.servers)) if (s.type === 'bot' && s.status === 'running') { s.status = 'stopped'; s.pid = null; }
checkTools();
setInterval(sampleProcs, 1000);
setInterval(purgeExpired, 60000);

// Background errors are logged instead of killing the platform and every bot on it
process.on('unhandledRejection', e => console.error('[unhandledRejection]', e));
process.on('uncaughtException', e => console.error('[uncaughtException]', e));

const shutdown = () => {
  for (const p of procs.values()) signalProc(p, 'SIGTERM');
  writeDB();
  process.exit(0);
};
process.on('SIGINT', shutdown);
process.on('SIGTERM', shutdown);

server.on('error', e => {
  console.error(e.code === 'EADDRINUSE' ? `المنفذ ${PORT} مستخدم بالفعل` : e.message);
  process.exit(1);
});
server.listen(PORT, () => console.log(`ICO Host running on http://localhost:${PORT}`));
