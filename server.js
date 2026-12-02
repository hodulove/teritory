const http = require('http'), fs = require('fs'), path = require('path');
const { WebSocketServer } = require('ws');
const N = 160, W = 4000, H = 2600, BASE_SP = 50, CD = 25000;
const SAVE = path.join(__dirname, 'state.json');
const dist = (a, b) => Math.hypot(a.x - b.x, a.y - b.y);
function rng(s){return()=>{s|=0;s=s+0x6D2B79F5|0;let t=Math.imul(s^s>>>15,1|s);t=t+Math.imul(t^t>>>7,61|t)^t;return((t^t>>>14)>>>0)/4294967296}}
const R = rng(20260), P = []; let tr = 0;
while (P.length < N && tr++ < 20000) { const p = { x: 70 + R() * (W - 140), y: 70 + R() * (H - 140) }; if (P.every(q => dist(p, q) > 150)) P.push(p); }
const blank = () => ({ o: 0, hp: 0, bar: 0, bt: 0, bs: [], links: [], gen: 0, by: '', t: 0 });
let nodes = P.map(blank);
const players = new Map(); // token -> record
// 레벨업에 필요한 경험치 (Lv1→2, Lv2→3, ... Lv9→10). 최고 레벨은 10.
// 경험치 획득량 / 수집 재료 범위 (화면의 규칙 정보창에도 그대로 전달된다)
const XPG = { rich: 8, enemy: 5, capture: 20, tri: 1000 }; // tri: 삼각형 면적 몇당 경험치 1
const REW = { rich: { m: [4, 7], c: [1, 3] }, enemy: { m: [1, 3], c: [0, 1] } };
const roll = ([a, b]) => a + Math.floor(Math.random() * (b - a + 1));
const NEED = [130, 200, 320, 700, 1300, 2500, 6000, 15000, 40000], MAXLV = NEED.length + 1;
const need = l => l >= MAXLV ? 0 : NEED[l - 1], spd = l => Math.min(90, BASE_SP + 4 * (l - 1));
// 배리어 / 공격 아이템 1~5단계 (m: 금속, c: 수정, add: 배리어 강도, dmg: 피해량, xp: 경험치)
const TB = [
  { m: 5, c: 1, add: 50, xp: 3 },
  { m: 12, c: 4, add: 120, xp: 8 },
  { m: 28, c: 10, add: 260, xp: 16 },
  { m: 60, c: 24, add: 520, xp: 30 },
  { m: 130, c: 55, add: 1000, xp: 55 }];
const TA = [
  { m: 4, c: 2, dmg: 30, xp: 5 },
  { m: 10, c: 5, dmg: 80, xp: 12 },
  { m: 24, c: 12, dmg: 180, xp: 25 },
  { m: 55, c: 28, dmg: 400, xp: 45 },
  { m: 120, c: 60, dmg: 900, xp: 80 }];
// 제작 해금 레벨: T1=Lv1, T2=Lv2, T3=Lv4, T4=Lv6, T5=Lv10
[1, 2, 4, 6, 10].forEach((l, i) => { TB[i].lv = l; TA[i].lv = l; });
// 노드 레벨: 점령 후 경과 시간에 따라 Lv1(0h) → Lv2(1h) → Lv3(3h) → Lv4(12h). mul은 수집 보상 배수.
const NL = [{ h: 0, mul: 1 }, { h: 1, mul: 1.5 }, { h: 3, mul: 2 }, { h: 12, mul: 3 }];
const nodeLv = n => {
  if (!n.o || !n.t) return 1;
  const h = (Date.now() - n.t) / 3600000; let L = 1;
  NL.forEach((x, i) => { if (h >= x.h) L = i + 1; });
  return L;
};
// 노드의 배리어는 bs 배열(단계별 슬롯)로 보관하고, bar(총량)와 bt(가장 높은 단계)는 여기서 계산한다.
const sync = n => { n.bar = n.bs.reduce((x, b) => x + b.v, 0); n.bt = n.bs.reduce((m, b) => Math.max(m, b.k), 0); };
const norm = n => { if (!n.bs) { n.bs = n.bar > 0 ? [{ k: Math.max(1, n.bt || 1), by: '알 수 없음', pid: '', v: n.bar }] : []; } return n; };
const maxLink = l => Math.min(700, 350 + 40 * (l - 1)); // Lv10에서 최대 700
const LVT = Array.from({ length: MAXLV }, (_, i) => ({ lv: i + 1, need: need(i + 1), sp: spd(i + 1), range: maxLink(i + 1) }));
const ri = n => Math.floor(Math.random() * n);

function applyState(d) {
  if (!d || !d.nodes || d.nodes.length !== P.length) return;
  nodes = d.nodes.map(norm);
  for (const r of d.recs || []) {
    const q = { ...r, online: false, conns: 0 };
    if (q.lvl > MAXLV) { q.lvl = MAXLV; q.xp = 0; q.sp = spd(MAXLV); }
    if (!q.bi) { q.bi = [q.barrier || 0, 0, 0, 0, 0]; q.ai = [q.attack || 0, 0, 0, 0, 0]; delete q.barrier; delete q.attack; }
    players.set(r.token, q);
  }
}
try { applyState(JSON.parse(fs.readFileSync(SAVE, 'utf8'))); } catch (e) {}

// 외부 저장소(Upstash Redis REST). 환경변수가 없으면 파일 저장만 쓴다.
const R_URL = process.env.UPSTASH_REDIS_REST_URL, R_TOK = process.env.UPSTASH_REDIS_REST_TOKEN, R_KEY = 'territory:state';
const useRemote = !!(R_URL && R_TOK && typeof fetch === 'function');
const redis = async cmd => {
  const res = await fetch(R_URL, { method: 'POST', headers: { Authorization: 'Bearer ' + R_TOK, 'Content-Type': 'application/json' }, body: JSON.stringify(cmd) });
  if (!res.ok) throw new Error('redis ' + res.status);
  const j = await res.json(); if (j.error) throw new Error(j.error); return j.result;
};
async function loadRemote() {
  for (let k = 0; k < 4; k++) {
    try { const v = await redis(['GET', R_KEY]); if (v) applyState(JSON.parse(v)); console.log('remote state:', v ? 'loaded' : 'empty'); return; }
    catch (e) { console.log('remote load failed:', e.message); await new Promise(r => setTimeout(r, 1500)); }
  }
  // 불러오지 못한 채 시작하면 빈 상태로 저장소를 덮어쓰게 되므로 시작하지 않는다.
  console.log('remote unavailable, exiting to protect saved data'); process.exit(1);
}
let lastSaved = '', saving = false;
async function save() {
  const body = JSON.stringify({ nodes, recs: [...players.values()].map(r => ({ ...r, online: false, conns: 0 })) });
  try { fs.writeFileSync(SAVE, body); } catch (e) {}
  if (!useRemote || body === lastSaved || saving) return;
  saving = true;
  try { await redis(['SET', R_KEY, body]); lastSaved = body; } catch (e) { console.log('remote save failed:', e.message); }
  saving = false;
}
setInterval(save, 30000);
process.on('SIGTERM', () => { Promise.race([save(), new Promise(r => setTimeout(r, 4000))]).then(() => process.exit(0)); });
console.log('players loaded from file:', players.size, useRemote ? '(remote storage on)' : '(remote storage off)');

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
function gain(p, x) {
  if (p.lvl >= MAXLV) return;
  p.xp += x;
  while (p.lvl < MAXLV && p.xp >= need(p.lvl)) { p.xp -= need(p.lvl); p.lvl++; p.sp = spd(p.lvl); }
  if (p.lvl >= MAXLV) p.xp = 0;
}

// i번 노드를 꼭짓점으로 갖는 삼각형(세 노드가 서로 링크로 연결된 경우)을 모두 찾는다.
function trisAt(i, E) {
  const has = new Set(E.map(([a, b]) => a * 1000 + b)), link = (a, b) => has.has(Math.min(a, b) * 1000 + Math.max(a, b));
  const nb = []; for (const [a, b] of E) { if (a == i) nb.push(b); else if (b == i) nb.push(a); }
  const out = [];
  for (let x = 0; x < nb.length; x++) for (let y = x + 1; y < nb.length; y++) if (link(nb[x], nb[y])) out.push([i, nb[x], nb[y]]);
  return out;
}
const triArea = ([a, b, c]) => Math.abs((P[b].x - P[a].x) * (P[c].y - P[a].y) - (P[c].x - P[a].x) * (P[b].y - P[a].y)) / 2;
const triKey = t => t.slice().sort((x, y) => x - y).join();
const triXp = t => Math.max(1, Math.round(triArea(t) / XPG.tri)); // 면적 1,000당 경험치 1 (영역 점수 10당 1), 최소 1

function tryLinks(p, i) {
  const range = maxLink(p.lvl), E = edges(), have = new Set(); let deg = 0;
  const beforeTris = new Set(trisAt(i, E).map(triKey));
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
  let triMsg = '';
  if (added) {
    const fresh = trisAt(i, edges()).filter(t => !beforeTris.has(triKey(t)));
    if (fresh.length) {
      const area = fresh.reduce((x, t) => x + triArea(t), 0), xp = fresh.reduce((x, t) => x + triXp(t), 0);
      gain(p, xp);
      triMsg = ' 🔺 삼각형 ' + fresh.length + '개 완성! 영역 +' + Math.round(area / 100) + ' → 경험치 +' + xp;
    }
  }
  if (added) return '🔗 링크 ' + added + '개 연결됨 (사거리 ' + range + ')' + triMsg;
  if (!first) return have.size ? '가까운 노드들과 이미 모두 연결돼 있어요.' : '연결할 수 있는 노드가 없어요.';
  if (first.why == 'range') return '';
  if (first.why == 'cap') return '연결 실패: 이 노드는 이미 링크가 3개예요.';
  return '연결 실패: #' + (first.j + 1) + '와 잇는 선이 기존 링크와 교차해요.';
}

function startNode(team) {
  const all = P.map((_, i) => i), pick = a => a[ri(a.length)];
  const free = all.filter(i => !nodes[i].o);
  if (free.length) return pick(free);
  const mine = all.filter(i => nodes[i].o == team);
  if (mine.length) return pick(mine);
  const s = all.sort((a, b) => P[a].x - P[b].x);
  return team == 1 ? s[0] : s[s.length - 1];
}

function act(p, a, k) {
  k = k | 0;
  if (a == 'craftB' || a == 'craftA') {
    const t = (a == 'craftB' ? TB : TA)[k - 1], inv = a == 'craftB' ? p.bi : p.ai;
    if (!t || p.lvl < t.lv || p.metal < t.m || p.crystal < t.c) return;
    p.metal -= t.m; p.crystal -= t.c; inv[k - 1]++; return;
  }
  const q = posOf(p, Date.now()); if (q.at < 0) return;
  const i = q.at, n = norm(nodes[i]), dead = n.hp + n.bar <= 0, own = n.o == p.team;
  if (a == 'collect') {
    const now = Date.now(); if ((p.cd[i] || 0) > now) return;
    p.cd[i] = now + CD;
    const rich = own || !n.o, L = nodeLv(n), mul = NL[L - 1].mul, rw = rich ? REW.rich : REW.enemy;
    const m = Math.round(roll(rw.m) * mul), cr = Math.round(roll(rw.c) * mul);
    p.metal += m; p.crystal += cr;
    gain(p, Math.round((rich ? XPG.rich : XPG.enemy) * mul));
    return '⛏️ 금속 +' + m + ' · 수정 +' + cr + (L > 1 ? ' (노드 Lv' + L + ' ×' + mul + ')' : '');
  } else if (a == 'capture') {
    if (own || (n.o && !dead)) return;
    nodes[i] = { o: p.team, hp: 50, bar: 0, bt: 0, bs: [], gen: n.gen + 1, links: [], by: p.name, t: Date.now() };
    const r = tryLinks(p, i);
    gain(p, XPG.capture);
    return '🚩 점령!' + (r ? ' ' + r : '');
  } else if (a == 'link') {
    if (!own) return;
    return tryLinks(p, i);
  } else if (a == 'attack') {
    const t = TA[k - 1];
    if (!t || !n.o || own || dead || !(p.ai[k - 1] > 0)) return;
    p.ai[k - 1]--;
    let d = t.dmg;
    n.bs.sort((x, y) => y.k - x.k);               // 높은 단계 배리어부터 깎임
    for (const b of n.bs) { const x = Math.min(d, b.v); b.v -= x; d -= x; if (d <= 0) break; }
    n.bs = n.bs.filter(b => b.v > 0); sync(n);    // 파괴된 배리어는 슬롯이 비워짐
    n.hp = Math.max(0, n.hp - d);
    gain(p, t.xp);
  } else if (a == 'barrier') {
    const t = TB[k - 1];
    if (!t || !own || !(p.bi[k - 1] > 0)) return;
    if (n.bs.some(b => b.pid === p.id)) return '이 노드에는 이미 내가 설치한 배리어가 있어요. (노드당 1개)';
    if (n.bs.some(b => b.k === k)) return '이 노드에는 이미 T' + k + ' 배리어가 설치돼 있어요. 다른 단계를 설치하세요.';
    p.bi[k - 1]--; n.bs.push({ k, by: p.name, pid: p.id, v: t.add }); sync(n);
    gain(p, t.xp);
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
      me: r ? { lvl: r.lvl, xp: r.xp, need: need(r.lvl), metal: r.metal, crystal: r.crystal, bi: r.bi, ai: r.ai, cd: r.cd, sp: r.sp, range: maxLink(r.lvl) } : null }));
  }
}
const chatLog = [];
function chatMsg(ws, m) {
  const r = ws.rec, now = Date.now();
  if (now - (ws.lastChat || 0) < 700) return;
  const text = String(m.text || '').replace(/\s+/g, ' ').trim().slice(0, 100);
  if (!text) return;
  ws.lastChat = now;
  const ch = m.ch == 'team' ? 'team' : 'all';
  const msg = { t: 'chat', name: r.name, team: r.team, text, ch, ts: now };
  if (ch == 'all') { chatLog.push(msg); if (chatLog.length > 30) chatLog.shift(); }
  const s = JSON.stringify(msg);
  for (const c of wss.clients) if (c.readyState === 1 && c.rec && (ch == 'all' || c.rec.team === r.team)) c.send(s);
}
const sendLog = ws => ws.send(JSON.stringify({ t: 'chatlog', log: chatLog }));
wss.on('connection', ws => {
  ws.pid = Math.random().toString(36).slice(2, 10);
  ws.send(JSON.stringify({ t: 'init', P, W, H, TB, TA, NL, LVT, XPG, REW, CD }));
  ws.on('message', raw => {
    let m, text; try { m = JSON.parse(raw); } catch { return; }
    if (m.t == 'hello') {
      if (typeof m.token !== 'string' || m.token.length < 8 || m.token.length > 64) return;
      if (ws.rec) return;
      ws.token = m.token;
      const r = players.get(m.token);
      if (r) { ws.rec = r; r.conns = (r.conns || 0) + 1; r.online = true; sendLog(ws); }
    } else if (m.t == 'join') {
      if (ws.rec || !ws.token || (m.team != 1 && m.team != 2)) return;
      const i = startNode(m.team);
      const r = { token: ws.token, id: ws.pid, name: String(m.name || '플레이어').slice(0, 8), team: m.team,
        fx: P[i].x, fy: P[i].y, tx: P[i].x, ty: P[i].y, t0: 0, dest: i, sp: BASE_SP,
        lvl: 1, xp: 0, metal: 5, crystal: 1, bi: [0, 0, 0, 0, 0], ai: [0, 0, 0, 0, 0], cd: {}, online: true, conns: 1 };
      players.set(ws.token, r); ws.rec = r; sendLog(ws);
    } else if (ws.rec && m.t == 'move') {
      const i = m.i | 0; if (i < 0 || i >= N) return;
      const p = ws.rec, q = posOf(p, Date.now());
      Object.assign(p, { fx: q.x, fy: q.y, tx: P[i].x, ty: P[i].y, t0: Date.now(), dest: i });
    } else if (ws.rec && m.t == 'act') {
      text = act(ws.rec, m.a, m.k);
    } else if (ws.rec && m.t == 'chat') { chatMsg(ws, m); return; }
    else return;
    broadcast();
    if (text) ws.send(JSON.stringify({ t: 'msg', text }));
  });
  ws.on('close', () => { if (ws.rec) { ws.rec.conns = Math.max(0, (ws.rec.conns || 1) - 1); if (ws.rec.conns === 0) ws.rec.online = false; } broadcast(); });
});
const PORT = process.env.PORT || 3000;
(useRemote ? loadRemote() : Promise.resolve()).then(() => server.listen(PORT, () => console.log('listening on ' + PORT)));
