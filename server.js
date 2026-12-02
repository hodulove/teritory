const http = require('http'), fs = require('fs'), path = require('path');
const { WebSocketServer } = require('ws');
const N = 60, W = 2400, H = 1600, BASE_SP = 50, CD = 25000;
const SAVE = path.join(__dirname, 'state.json');
const dist = (a, b) => Math.hypot(a.x - b.x, a.y - b.y);
function rng(s){return()=>{s|=0;s=s+0x6D2B79F5|0;let t=Math.imul(s^s>>>15,1|s);t=t+Math.imul(t^t>>>7,61|t)^t;return((t^t>>>14)>>>0)/4294967296}}
const R = rng(20260), P = []; let tr = 0;
while (P.length < N && tr++ < 20000) { const p = { x: 70 + R() * (W - 140), y: 70 + R() * (H - 140) }; if (P.every(q => dist(p, q) > 150)) P.push(p); }
const blank = () => ({ o: 0, hp: 0, bar: 0, links: [], gen: 0 });
let nodes = P.map(blank);
const players = new Map(); // token -> record
const need = l => 60 * l, spd = l => Math.min(90, BASE_SP + 4 * (l - 1)), dmg = l => 30 + 4 * (l - 1);
const maxLink = l => Math.min(700, 350 + 30 * (l - 1));
const ri = n => Math.floor(Math.random() * n);

try {
  const d = JSON.parse(fs.readFileSync(SAVE, 'utf8'));
  if (d.nodes && d.nodes.length === P.length) nodes = d.nodes;
  for (const r of d.recs || []) players.set(r.token, { ...r, online: false, conns: 0 });
  console.log('loaded', players.size, 'players');
} catch (e) {}
function save() {
  try { fs.writeFileSync(SAVE, JSON.stringify({ nodes, recs: [...players.values()].map(r => ({ ...r, online: false, conns: 0 })) })); } catch (e) {}
}
setInterval(save, 30000);
process.on('SIGTERM', () => { save(); process.exit(0); });

const ccw = (a,b,c) => (c.y-a.y)*(b.x-a.x) > (b.y-a.y)*(c.x-a.x);
const cross = (a,b,c,d) => ccw(a,c,d)!=ccw(b,c,d) && ccw(a,b,c)!=ccw(a,b,d);
function posOf(p, now) {
  if (p.dest < 0) return { x: p.tx, y: p.ty, at: -1 };
  const d = Math.hypot(p.tx - p.fx, p.ty - p.fy), e = (now - p.t0) / 1000 * p.sp;
  if (e >= d) return { x: p.tx, y: p.ty, at: p.dest };
  return { x: p.fx + (p.tx - p.fx) * e / d, y: p.fy + (p.ty - p.fy) * e / d, at: -1 };
}
function edges() {
  const E = [];
  for (let a = 0; a < N; a++) for (let b = a + 1; b < N; b++) {
    const A = nodes[a], B = nodes[b];
    if (A.o && A.o == B.o && (A.links.includes(b + ':' + B.gen) || B.links.includes(a + ':' + A.gen))) E.push([a, b]);
  }
  return E;
}
function gain(p, x) { p.xp += x; while (p.xp >= need(p.lvl)) { p.xp -= need(p.lvl); p.lvl++; p.sp = spd(p.lvl); } }

function tryLinks(p, i) {
  const range = maxLink(p.lvl), E = edges(), have = new Set(); let deg = 0;
  for (const [a, b] of E) if (a == i || b == i) { deg++; have.add(a == i ? b : a); }
  const cand = []; for (let j = 0; j < N; j++) if (j != i && nodes[j].o == p.team) cand.push(j);
  if (!cand.length) return '연결할 다른 우리 팀 노드가 아직 없어요.';
  cand.sort((x, y) => dist(P[i], P[x]) - dist(P[i], P[y]));
  const ln = nodes[i].links.slice(); let added = 0, first = null;
  for (const j of cand) {
    if (have.has(j)) continue;
    const d = Math.round(dist(P[i], P[j])); let why = '';
    if (d > range) why = 'range';
    else if (deg + added >= 3) why = 'cap';
    else if (E.some(([x, y]) => x != i && x != j && y != i && y != j && cross(P[i], P[j], P[x], P[y]))) why = 'cross';
    if (!why) { ln.push(j + ':' + nodes[j].gen); added++; continue; }
    if (!first) first = { j, d, why };
  }
  nodes[i].links = ln;
  if (added) return '🔗 링크 ' + added + '개 연결됨 (사거리 ' + range + ')';
  if (!first) return have.size ? '가까운 노드들과 이미 모두 연결돼 있어요.' : '연결할 수 있는 노드가 없어요.';
  if (first.why == 'range') return '연결 실패: 가장 가까운 연결 대상 #' + (first.j + 1) + '까지 거리 ' + first.d + ', 사거리 ' + range + ' → ' + (first.d - range) + ' 부족해요. 레벨업하면 사거리가 늘어납니다.';
  if (first.why == 'cap') return '연결 실패: 이 노드는 이미 링크가 3개예요.';
  return '연결 실패: #' + (first.j + 1) + '와 잇는 선이 기존 링크와 교차해요.';
}

function act(p, a) {
  if (a == 'craftB') { if (p.metal >= 5 && p.crystal >= 1) { p.metal -= 5; p.crystal -= 1; p.barrier++; } return; }
  if (a == 'craftA') { if (p.metal >= 4 && p.crystal >= 2) { p.metal -= 4; p.crystal -= 2; p.attack++; } return; }
  const q = posOf(p, Date.now()); if (q.at < 0) return;
  const i = q.at, n = nodes[i], dead = n.hp + n.bar <= 0, own = n.o == p.team;
  if (a == 'collect') {
    const now = Date.now(); if ((p.cd[i] || 0) > now) return;
    p.cd[i] = now + CD;
    p.metal += own ? 4 + ri(4) : 1 + ri(3);
    p.crystal += own ? 1 + ri(3) : ri(2);
    gain(p, own ? 8 : 5);
  } else if (a == 'capture') {
    if (own || (n.o && !dead)) return;
    nodes[i] = { o: p.team, hp: 50, bar: 0, gen: n.gen + 1, links: [] };
    const r = tryLinks(p, i);
    gain(p, 20);
    return '🚩 점령! ' + r;
  } else if (a == 'link') {
    if (!own) return;
    return tryLinks(p, i);
  } else if (a == 'attack') {
    if (!n.o || own || dead || p.attack < 1) return;
    p.attack--; let d = dmg(p.lvl); const x = Math.min(d, n.bar); n.bar -= x; d -= x; n.hp = Math.max(0, n.hp - d);
    gain(p, 5);
  } else if (a == 'barrier') {
    if (!own || p.barrier < 1 || n.bar >= 100) return;
    p.barrier--; n.bar = Math.min(100, n.bar + 50 + 5 * (p.lvl - 1)); gain(p, 3);
  } else if (a == 'repair') {
    if (!own || n.hp >= 100 || p.metal < 2) return;
    p.metal -= 2; n.hp = Math.min(100, n.hp + 30);
  }
}

const server = http.createServer((req, res) => {
  fs.readFile(path.join(__dirname, 'index.html'), (e, d) => {
    if (e) { res.writeHead(404); return res.end('index.html not found'); }
    res.writeHead(200, { 'Content-Type': 'text/html; charset=utf-8' }); res.end(d);
  });
});
const wss = new WebSocketServer({ server });

function broadcast() {
  const pub = [...players.values()].filter(r => r.online).map(r => ({ id: r.id, name: r.name, team: r.team,
    fx: r.fx, fy: r.fy, tx: r.tx, ty: r.ty, t0: r.t0, dest: r.dest, sp: r.sp, lvl: r.lvl }));
  const base = { t: 's', now: Date.now(), nodes, players: pub };
  for (const c of wss.clients) {
    if (c.readyState !== 1) continue;
    const r = c.rec;
    c.send(JSON.stringify({ ...base, id: r ? r.id : c.pid,
      me: r ? { lvl: r.lvl, xp: r.xp, need: need(r.lvl), metal: r.metal, crystal: r.crystal, barrier: r.barrier, attack: r.attack, cd: r.cd, sp: r.sp, range: maxLink(r.lvl) } : null }));
  }
}
wss.on('connection', ws => {
  ws.pid = Math.random().toString(36).slice(2, 10);
  ws.send(JSON.stringify({ t: 'init', P, W, H }));
  ws.on('message', raw => {
    let m, text; try { m = JSON.parse(raw); } catch { return; }
    if (m.t == 'hello') {
      if (typeof m.token !== 'string' || m.token.length < 8 || m.token.length > 64) return;
      if (ws.rec) return;
      ws.token = m.token;
      const r = players.get(m.token);
      if (r) { ws.rec = r; r.conns = (r.conns || 0) + 1; r.online = true; }
    } else if (m.t == 'join') {
      if (ws.rec || !ws.token || (m.team != 1 && m.team != 2)) return;
      const s = P.map((_, i) => i).sort((a, b) => P[a].x - P[b].x), i = m.team == 1 ? s[0] : s[N - 1];
      const r = { token: ws.token, id: ws.pid, name: String(m.name || '플레이어').slice(0, 8), team: m.team,
        fx: P[i].x, fy: P[i].y, tx: P[i].x, ty: P[i].y, t0: 0, dest: i, sp: BASE_SP,
        lvl: 1, xp: 0, metal: 5, crystal: 1, barrier: 0, attack: 0, cd: {}, online: true, conns: 1 };
      players.set(ws.token, r); ws.rec = r;
    } else if (ws.rec && m.t == 'move') {
      const i = m.i | 0; if (i < 0 || i >= N) return;
      const p = ws.rec, q = posOf(p, Date.now());
      Object.assign(p, { fx: q.x, fy: q.y, tx: P[i].x, ty: P[i].y, t0: Date.now(), dest: i });
    } else if (ws.rec && m.t == 'act') {
      text = act(ws.rec, m.a);
    } else return;
    broadcast();
    if (text) ws.send(JSON.stringify({ t: 'msg', text }));
  });
  ws.on('close', () => { if (ws.rec) { ws.rec.conns = Math.max(0, (ws.rec.conns || 1) - 1); if (ws.rec.conns === 0) ws.rec.online = false; } broadcast(); });
});
const PORT = process.env.PORT || 3000;
server.listen(PORT, () => console.log('listening on ' + PORT));
