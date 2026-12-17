/*
 * GHOST SHOOTER ONLINE - signaling + matchmaking server
 * ----------------------------------------------------
 * Zero dependencies. Needs only Node.js 16 or newer:   node server.js
 *
 *  - Serves the game at  http://<this-pc>:3000/
 *  - WebSocket matchmaking at /ws  (create room, room list, join, WebRTC signaling relay)
 *  - The game itself still travels phone-to-phone (WebRTC data channels).
 *    This server only introduces players to each other, so it uses almost no bandwidth.
 *
 * Optional environment variables
 *   PORT         port to listen on                         (default 3000)
 *   TURN_URL     turn:host:3478 (comma separated allowed)  (default none)
 *   TURN_USER    TURN user name
 *   TURN_PASS    TURN password
 *   ICE_SERVERS  full JSON array of iceServers (overrides everything above)
 *   GAME_FILE    path of the game html                     (default public/index.html)
 */
'use strict';
const http = require('http');
const fs = require('fs');
const path = require('path');
const zlib = require('zlib');
const crypto = require('crypto');
const os = require('os');

const PORT = process.env.PORT !== undefined ? +process.env.PORT : 3000;
const PUBLIC_DIR = path.join(__dirname, 'public');
const GAME_FILE = process.env.GAME_FILE || path.join(PUBLIC_DIR, 'index.html');
const MAX_ROOMS = 400;
const MAX_MSG = 24 * 1024;            // biggest accepted websocket message (SDP is ~3 KB)
const HOST_GRACE_MS = 45000;          // how long a room survives when its host loses the connection
const PENDING_MS = 60000;             // how long a joiner may keep signalling with the host
const IDLE_MS = 50000;                // drop connections that are silent this long (client pings every 5 s)
const CODE_ALPHABET = 'ABCDEFGHJKLMNPQRSTUVWXYZ23456789'; // no 0/O/1/I

/* ------------------------------------------------------------------ ICE */
function iceServers() {
  if (process.env.ICE_SERVERS) {
    try { const j = JSON.parse(process.env.ICE_SERVERS); if (Array.isArray(j)) return j; } catch (e) { /* fall through */ }
  }
  const a = [{ urls: ['stun:stun.l.google.com:19302', 'stun:stun1.l.google.com:19302', 'stun:stun.cloudflare.com:3478'] }];
  if (process.env.TURN_URL) {
    a.push({ urls: process.env.TURN_URL.split(',').map(s => s.trim()).filter(Boolean), username: process.env.TURN_USER || '', credential: process.env.TURN_PASS || '' });
  }
  return a;
}

/* ------------------------------------------------------------ WebSocket */
const WS_GUID = '258EAFA5-E914-47DA-95CA-C5AB0DC85B11';

class Conn {
  constructor(sock, ip) {
    this.sock = sock; this.ip = ip; this.buf = Buffer.alloc(0); this.frag = null; this.fragOp = 0;
    this.open = true; this.last = Date.now(); this.id = null; this.name = 'Player'; this.sub = false;
    this.tokens = 40; this.tokT = Date.now(); this.strikes = 0; this.onmessage = null; this.onclose = null;
    sock.setNoDelay(true);
    sock.on('data', d => this.feed(d));
    sock.on('close', () => this.dead());
    sock.on('error', () => this.dead());
  }
  feed(chunk) {
    if (!this.open) return;
    this.buf = this.buf.length ? Buffer.concat([this.buf, chunk]) : chunk;
    if (this.buf.length > MAX_MSG * 4) return this.close(1009);
    for (;;) {
      const b = this.buf;
      if (b.length < 2) return;
      const fin = (b[0] & 0x80) !== 0, op = b[0] & 0x0f, masked = (b[1] & 0x80) !== 0;
      let len = b[1] & 0x7f, off = 2;
      if (len === 126) { if (b.length < 4) return; len = b.readUInt16BE(2); off = 4; }
      else if (len === 127) { if (b.length < 10) return; const big = b.readBigUInt64BE(2); if (big > BigInt(MAX_MSG)) return this.close(1009); len = Number(big); off = 10; }
      if (len > MAX_MSG) return this.close(1009);
      if (!masked) return this.close(1002);                 // clients must mask
      if (b.length < off + 4 + len) return;                 // wait for the rest of the frame
      const mask = b.subarray(off, off + 4);
      const pl = Buffer.allocUnsafe(len);
      for (let i = 0; i < len; i++) pl[i] = b[off + 4 + i] ^ mask[i & 3];
      this.buf = b.subarray(off + 4 + len);
      this.last = Date.now();
      if (op === 8) { this.close(1000); return; }
      if (op === 9) { this.raw(0x0a, pl); continue; }
      if (op === 10) continue;
      if (op === 1 || op === 2 || op === 0) {
        if (op !== 0) { this.frag = []; this.fragOp = op; }
        if (!this.frag) return this.close(1002);
        this.frag.push(pl);
        if (this.frag.reduce((n, x) => n + x.length, 0) > MAX_MSG) return this.close(1009);
        if (fin) {
          const msg = Buffer.concat(this.frag); this.frag = null;
          if (this.fragOp === 1 && this.onmessage) { try { this.onmessage(msg.toString('utf8')); } catch (e) { console.error('handler error:', e); } }
        }
      }
    }
  }
  raw(op, payload) {
    if (!this.open) return;
    const n = payload.length; let h;
    if (n < 126) { h = Buffer.from([0x80 | op, n]); }
    else if (n < 65536) { h = Buffer.alloc(4); h[0] = 0x80 | op; h[1] = 126; h.writeUInt16BE(n, 2); }
    else { h = Buffer.alloc(10); h[0] = 0x80 | op; h[1] = 127; h.writeBigUInt64BE(BigInt(n), 2); }
    try { this.sock.write(Buffer.concat([h, payload])); } catch (e) { this.dead(); }
  }
  send(obj) { if (this.open) this.raw(1, Buffer.from(typeof obj === 'string' ? obj : JSON.stringify(obj))); }
  ping() { this.raw(9, Buffer.alloc(0)); }
  close(code) {
    if (!this.open) return;
    const p = Buffer.alloc(2); p.writeUInt16BE(code || 1000, 0);
    this.raw(8, p);
    this.open = false;
    try { this.sock.end(); } catch (e) { /* ignore */ }
    setTimeout(() => { try { this.sock.destroy(); } catch (e) { /* ignore */ } }, 400);
    this.dead(true);
  }
  dead(alreadyClosed) {
    if (this.gone) return; this.gone = true;
    if (!alreadyClosed) this.open = false;
    if (this.onclose) { try { this.onclose(); } catch (e) { console.error(e); } }
  }
}

/* ---------------------------------------------------------------- state */
const clients = new Map();     // id -> Conn
const rooms = new Map();       // code -> room
const hostRoom = new Map();    // hostId -> code
const memberRoom = new Map();  // joinerId -> code
let listTimer = null;
const stats = { started: Date.now(), joins: 0, created: 0 };

function clean(s, n) { return String(s == null ? '' : s).replace(/[<>&"\\\u0000-\u001f]/g, '').trim().slice(0, n); }
function validId(s) { return typeof s === 'string' && /^[A-Za-z0-9_-]{3,20}$/.test(s); }
function newCode() {
  for (let k = 0; k < 200; k++) {
    let c = '';
    for (let i = 0; i < 4; i++) c += CODE_ALPHABET[crypto.randomInt(CODE_ALPHABET.length)];
    if (!rooms.has(c)) return c;
  }
  return null;
}
function toClient(id, obj) { const c = clients.get(id); if (c) c.send(obj); return !!c; }

function publicRooms() {
  const out = [];
  rooms.forEach(r => {
    if (r.hostOff || r.state !== 'lobby') return;
    out.push({ code: r.code, name: r.name, host: r.host, n: r.n, lim: r.lim, map: r.map, state: r.state, age: Math.round((Date.now() - r.created) / 1000) });
  });
  out.sort((a, b) => a.age - b.age);
  return out.slice(0, 60);
}
function scheduleList() {
  if (listTimer) return;
  listTimer = setTimeout(() => {
    listTimer = null;
    const msg = JSON.stringify({ t: 'rooms', rooms: publicRooms() });
    clients.forEach(c => { if (c.sub) c.send(msg); });
  }, 300);
}

function closeRoom(code, why) {
  const r = rooms.get(code); if (!r) return;
  if (r.timer) clearTimeout(r.timer);
  rooms.delete(code);
  if (hostRoom.get(r.hostId) === code) hostRoom.delete(r.hostId);
  r.pending.forEach((t, id) => { if (memberRoom.get(id) === code) memberRoom.delete(id); toClient(id, { t: 'closed', code, why: why || 'closed' }); });
  scheduleList();
}

function dropMember(id, notifyHost) {
  const code = memberRoom.get(id); if (!code) return;
  memberRoom.delete(id);
  const r = rooms.get(code); if (!r) return;
  r.pending.delete(id);
  if (notifyHost) toClient(r.hostId, { t: 'peerleft', id });
}

/* ------------------------------------------------------------- protocol */
function onMessage(c, text) {
  // rate limit: 40 burst, 25 per second
  const now = Date.now();
  c.tokens = Math.min(40, c.tokens + (now - c.tokT) / 40); c.tokT = now;
  if (--c.tokens < 0) { if (++c.strikes > 5) return c.close(1008); return c.send({ t: 'err', code: 'rate', msg: 'Too many messages' }); }
  let m; try { m = JSON.parse(text); } catch (e) { return; }
  if (!m || typeof m.t !== 'string') return;

  if (m.t === 'png') return c.send({ t: 'pog', ts: m.ts, now });

  if (m.t === 'hi') {
    if (!validId(m.id)) return c.send({ t: 'err', code: 'id', msg: 'Bad id' });
    const old = clients.get(m.id);
    if (old && old !== c) { old.id = null; old.close(4001); }
    c.id = m.id; c.name = clean(m.name, 12) || 'Player'; clients.set(c.id, c);
    return c.send({ t: 'hi', id: c.id, ice: iceServers(), rooms: publicRooms(), now, v: 1 });
  }
  if (!c.id) return c.send({ t: 'err', code: 'hi', msg: 'Say hi first' });

  switch (m.t) {
    case 'sub': c.sub = !!m.on; if (c.sub) c.send({ t: 'rooms', rooms: publicRooms() }); return;
    case 'list': return c.send({ t: 'rooms', rooms: publicRooms() });

    case 'create': {
      const prev = hostRoom.get(c.id);
      let code = null;
      const want = typeof m.code === 'string' ? m.code.toUpperCase() : '';
      if (/^[A-Z2-9]{4}$/.test(want) && (!rooms.has(want) || rooms.get(want).hostId === c.id)) code = want;
      if (prev && prev !== code) closeRoom(prev, 'replaced');
      if (!code) {
        if (rooms.size >= MAX_ROOMS) return c.send({ t: 'err', code: 'busy', msg: 'Server is full, try again later' });
        code = newCode(); if (!code) return c.send({ t: 'err', code: 'busy', msg: 'No free room codes' });
      }
      dropMember(c.id, true);
      const old = rooms.get(code); if (old && old.timer) clearTimeout(old.timer);
      const r = {
        code, hostId: c.id, token: crypto.randomBytes(12).toString('hex'),
        name: clean(m.name, 20) || (c.name + "'s room"), host: clean(m.host, 12) || c.name,
        n: 1, lim: Math.max(2, Math.min(12, m.lim | 0 || 4)), map: clean(m.map, 22) || 'Ghost Compound',
        state: 'lobby', created: Date.now(), hostOff: false, timer: null, pending: old ? old.pending : new Map(), known: old ? old.known : new Set()
      };
      rooms.set(code, r); hostRoom.set(c.id, code); stats.created++;
      c.send({ t: 'created', code, token: r.token });
      scheduleList(); return;
    }

    case 'resume': {
      const r = rooms.get(String(m.code || '').toUpperCase());
      if (!r || r.token !== m.token) return c.send({ t: 'err', code: 'nf', msg: 'Room no longer exists' });
      if (r.timer) { clearTimeout(r.timer); r.timer = null; }
      if (r.hostId !== c.id) { if (hostRoom.get(r.hostId) === r.code) hostRoom.delete(r.hostId); r.hostId = c.id; }
      hostRoom.set(c.id, r.code); r.hostOff = false;
      c.send({ t: 'resumed', code: r.code, pending: Array.from(r.pending.keys()) });
      r.pending.forEach((t, id) => toClient(id, { t: 'hostback', code: r.code }));
      scheduleList(); return;
    }

    case 'upd': {
      const r = rooms.get(hostRoom.get(c.id)); if (!r) return;
      if (m.n != null) r.n = Math.max(1, Math.min(r.lim, m.n | 0));
      if (m.lim != null) r.lim = Math.max(2, Math.min(12, m.lim | 0));
      if (m.name != null) r.name = clean(m.name, 20) || r.name;
      if (m.map != null) r.map = clean(m.map, 22) || r.map;
      if (m.host != null) r.host = clean(m.host, 12) || r.host;
      if (m.state === 'lobby' || m.state === 'playing') r.state = m.state;
      scheduleList(); return;
    }

    case 'join': {
      const code = String(m.code || '').toUpperCase().replace(/[^A-Z0-9]/g, '');
      const r = rooms.get(code);
      if (!r) return c.send({ t: 'err', code: 'nf', msg: 'Room ' + code + ' was not found', for: 'join' });
      if (r.hostId === c.id) return c.send({ t: 'err', code: 'self', msg: 'This is your own room', for: 'join' });
      if (r.hostOff) return c.send({ t: 'err', code: 'hostoff', msg: 'The host lost connection, retrying...', for: 'join' });
      const known = r.known.has(c.id);   // players who were in this room before may always come back
      if (r.state !== 'lobby' && !known) return c.send({ t: 'err', code: 'locked', msg: 'The match already started', for: 'join' });
      if (r.n >= r.lim && !known) return c.send({ t: 'err', code: 'full', msg: 'The room is full', for: 'join' });
      if (r.pending.size >= 24 && !r.pending.has(c.id)) return c.send({ t: 'err', code: 'busy', msg: 'Too many players are joining', for: 'join' });
      const prev = memberRoom.get(c.id); if (prev && prev !== code) dropMember(c.id, true);
      r.pending.set(c.id, Date.now()); r.known.add(c.id); memberRoom.set(c.id, code); stats.joins++;
      c.send({ t: 'joining', code, hostId: r.hostId, name: r.name });
      toClient(r.hostId, { t: 'jreq', from: c.id, name: c.name, rejoin: !!m.rejoin });
      return;
    }

    case 'sig': {  // relay WebRTC offer / answer / ice between a host and one of its joiners
      if (typeof m.to !== 'string' || m.d == null) return;
      const hc = hostRoom.get(c.id);
      if (hc) { const r = rooms.get(hc); if (r && r.pending.has(m.to)) { r.pending.set(m.to, Date.now()); toClient(m.to, { t: 'sig', from: c.id, d: m.d }); } return; }
      const mc = memberRoom.get(c.id);
      if (mc) { const r = rooms.get(mc); if (r && r.hostId === m.to) { r.pending.set(c.id, Date.now()); toClient(r.hostId, { t: 'sig', from: c.id, d: m.d }); } }
      return;
    }

    case 'leave': {
      const code = hostRoom.get(c.id);
      if (code) closeRoom(code, 'The host closed the room');
      dropMember(c.id, true);
      return;
    }
    default: return;
  }
}

function onClose(c) {
  c.sub = false;
  if (!c.id) return;
  if (clients.get(c.id) !== c) return;       // a newer connection already replaced this one
  clients.delete(c.id);
  const code = hostRoom.get(c.id);
  if (code) {
    const r = rooms.get(code);
    if (r) {
      r.hostOff = true;
      r.pending.forEach((t, id) => toClient(id, { t: 'hostgone', code }));
      if (r.timer) clearTimeout(r.timer);
      r.timer = setTimeout(() => closeRoom(code, 'The host disconnected'), HOST_GRACE_MS);
      scheduleList();
    }
  }
  // a joiner stays "pending" for a while so a quick reconnect can keep signalling
}

/* ----------------------------------------------------------------- HTTP */
const MIME = { '.html': 'text/html; charset=utf-8', '.js': 'text/javascript; charset=utf-8', '.css': 'text/css', '.json': 'application/json', '.png': 'image/png', '.jpg': 'image/jpeg', '.svg': 'image/svg+xml', '.ico': 'image/x-icon', '.mp3': 'audio/mpeg', '.txt': 'text/plain; charset=utf-8' };
const gz = new Map(); // file -> {mtime, buf}

function sendFile(req, res, file) {
  fs.stat(file, (err, st) => {
    if (err || !st.isFile()) { res.writeHead(404, { 'Content-Type': 'text/plain' }); return res.end('Not found'); }
    const type = MIME[path.extname(file).toLowerCase()] || 'application/octet-stream';
    const headers = { 'Content-Type': type, 'Cache-Control': 'no-cache', 'Access-Control-Allow-Origin': '*' };
    const wantsGz = /\bgzip\b/.test(req.headers['accept-encoding'] || '') && /text|javascript|json|svg/.test(type);
    if (!wantsGz) { headers['Content-Length'] = st.size; res.writeHead(200, headers); return fs.createReadStream(file).pipe(res); }
    const cached = gz.get(file);
    const send = buf => { headers['Content-Encoding'] = 'gzip'; headers['Content-Length'] = buf.length; res.writeHead(200, headers); res.end(buf); };
    if (cached && cached.mtime === st.mtimeMs) return send(cached.buf);
    fs.readFile(file, (e, data) => { if (e) { res.writeHead(500); return res.end('Error'); } zlib.gzip(data, { level: 6 }, (e2, buf) => { if (e2) { res.writeHead(500); return res.end('Error'); } gz.set(file, { mtime: st.mtimeMs, buf }); send(buf); }); });
  });
}
function json(res, obj) { const s = JSON.stringify(obj); res.writeHead(200, { 'Content-Type': 'application/json', 'Access-Control-Allow-Origin': '*', 'Cache-Control': 'no-store' }); res.end(s); }

const server = http.createServer((req, res) => {
  const url = (req.url || '/').split('?')[0];
  if (url === '/health') return json(res, { ok: true, rooms: rooms.size, clients: clients.size, uptime: Math.round((Date.now() - stats.started) / 1000), created: stats.created, joins: stats.joins });
  if (url === '/rooms') return json(res, { rooms: publicRooms() });
  if (url === '/ice') return json(res, { ice: iceServers() });
  if (url === '/' || url === '/index.html' || url === '/game') return sendFile(req, res, GAME_FILE);
  const rel = path.normalize(decodeURIComponent(url)).replace(/^([/\\]*\.\.[/\\])+/, '');
  const file = path.join(PUBLIC_DIR, rel);
  if (!file.startsWith(PUBLIC_DIR)) { res.writeHead(403); return res.end('Forbidden'); }
  sendFile(req, res, file);
});

server.on('upgrade', (req, sock) => {
  const key = req.headers['sec-websocket-key'];
  if (!key || String(req.headers.upgrade || '').toLowerCase() !== 'websocket') { sock.destroy(); return; }
  const accept = crypto.createHash('sha1').update(key + WS_GUID).digest('base64');
  sock.write('HTTP/1.1 101 Switching Protocols\r\nUpgrade: websocket\r\nConnection: Upgrade\r\nSec-WebSocket-Accept: ' + accept + '\r\n\r\n');
  const ip = (req.headers['x-forwarded-for'] || '').split(',')[0].trim() || req.socket.remoteAddress;
  const c = new Conn(sock, ip);
  c.onmessage = t => onMessage(c, t);
  c.onclose = () => onClose(c);
});

/* ------------------------------------------------------------- upkeeping */
setInterval(() => {
  const now = Date.now();
  clients.forEach(c => { if (now - c.last > IDLE_MS) c.close(4000); else c.ping(); });
  rooms.forEach(r => r.pending.forEach((t, id) => {
    if (now - t > PENDING_MS && !(clients.get(id) && clients.get(id).open && false)) {
      // joiners that signalled long ago are finished (their WebRTC link no longer needs the server)
      r.pending.delete(id); if (memberRoom.get(id) === r.code) memberRoom.delete(id);
    }
  }));
}, 10000).unref();

function lanIps() {
  const out = [];
  const ifs = os.networkInterfaces();
  Object.keys(ifs).forEach(k => (ifs[k] || []).forEach(a => { if (a.family === 'IPv4' && !a.internal) out.push(a.address); }));
  return out;
}

if (require.main === module) {
  server.listen(PORT, '0.0.0.0', () => {
    const p = server.address().port;
    console.log('\n  GHOST SHOOTER ONLINE server is running\n');
    console.log('  Open the game on this computer :  http://localhost:' + p + '/');
    lanIps().forEach(ip => console.log('  Open the game on phones (Wi-Fi) :  http://' + ip + ':' + p + '/'));
    console.log('\n  Health check : http://localhost:' + p + '/health');
    console.log('  TURN relay   : ' + (process.env.TURN_URL || process.env.ICE_SERVERS ? 'configured' : 'not set (STUN only - see HOW_TO_RUN.md)'));
    console.log('  Game file    : ' + GAME_FILE + (fs.existsSync(GAME_FILE) ? '' : '   <-- NOT FOUND, put the game there') + '\n');
  });
  process.on('SIGINT', () => process.exit(0));
  process.on('SIGTERM', () => process.exit(0));
}

module.exports = { server, rooms, clients };
