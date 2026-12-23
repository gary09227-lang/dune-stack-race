/* 沙丘疊駝賽 — 連線（PeerJS）與畫面 */
(function () {
  'use strict';
  const G = window.DuneGame;
  const $ = (id) => document.getElementById(id);
  const esc = (s) => String(s).replace(/[&<>"']/g, (c) => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;', "'": '&#39;' }[c]));
  const PREFIX = 'dune-stack-race-';
  const COLORS = { white: '#f6f3ec', yellow: '#f2c94c', orange: '#ee8a3c', green: '#5fbf85', blue: '#4e95d0' };

  const MAX_RETRIES = 20;          // 訪客斷線後最多自動重連次數，之後改由玩家按「重新連線」
  const RETRY_DELAYS = [1000, 2000, 3000, 5000, 8000, 10000]; // 每次重試前等多久，最後一個值一直沿用
  const JOIN_TIMEOUT = 10000;      // 連線嘗試多久沒成功就放棄，換新的連線再試
  const PING_EVERY = 5000;         // 訪客多久向房主報到一次
  const GUEST_STALE = 15000;       // 訪客多久沒收到房主任何訊息，就視為斷線
  const HOST_STALE = 20000;        // 房主多久沒收到某位訪客任何訊息，就視為離線
  const SAVE_KEY = 'dune.save';    // 房主存檔（只存在這個分頁，重新整理後可接回）
  const SAVE_MAX_AGE = 6 * 3600 * 1000;
  const RATE_WINDOW = 5000, RATE_MAX = 40; // 每條連線 5 秒內最多處理的訊息數

  const DANMAKU_MAX = 30;          // 彈幕字數上限
  const DANMAKU_COOLDOWN = 1000;   // 自己兩則彈幕的最短間隔（毫秒）
  const DANMAKU_HOST_GAP = 500;    // 房主端的限速，放寬一點以容許網路延遲造成的擠壓
  const DANMAKU_LANE = 36;         // 每條彈幕軌道的高度（px）
  const DANMAKU_ACTIVE = 40;       // 畫面上（含排隊中）最多幾則，超過就丟棄

  const VOICE_QUEUE = 3;           // 語音最多排幾則，超過就略過最舊的
  const VOICE_STALE = 15000;       // 排隊太久的彈幕不唸（毫秒）
  const BOT_DELAY = 1400;          // 電腦玩家每一步前的停頓（毫秒），讓大家看得清楚
  const MAX_PLAYERS = 8;

  function randStr(n, alphabet) {
    const a = alphabet || 'abcdefghijkmnpqrstuvwxyz23456789';
    const buf = new Uint32Array(n);
    crypto.getRandomValues(buf);
    let s = '';
    for (let i = 0; i < n; i++) s += a[buf[i] % a.length];
    return s;
  }
  // 去除控制字元、限制長度
  const cleanName = (s) => String(s == null ? '' : s).replace(/[\u0000-\u001f\u007f-\u009f\u200b-\u200f\u202a-\u202e]/g, '').trim().slice(0, 12);

  // 彈幕文字：同上，但保留 \u200d，組合型 emoji 才不會被拆開
  const cleanDanmaku = (s) => Array.from(String(s == null ? '' : s).slice(0, 200)
    .replace(/[\u0000-\u001f\u007f-\u009f\u200b\u200c\u200e\u200f\u2028-\u202e\u2066-\u2069]/g, ' ')).slice(0, DANMAKU_MAX).join('').trim();

  // 每個分頁一個身分（重新整理仍保留，可重連）
  let myId = sessionStorage.getItem('dune.id');
  if (!myId || !/^p[a-z0-9]{8,16}$/.test(myId)) { myId = 'p' + randStr(12); sessionStorage.setItem('dune.id', myId); }

  const S = {
    joined: false, rejected: false, reconnectTimer: null, joinTimer: null, // 訪客連線狀態
    reopening: false, leaving: false, // 房主：重新整理後正在用原房號重開房間
    role: null, peer: null, conn: null, conns: new Map(), tokens: {},
    room: null, myName: '', lobby: [], game: null, view: null,
    tileMode: null, shownLeg: 0, shownFinal: false, animSeq: 0, disconnected: false, retries: 0,
    danmakuAt: {}, // 房主用：每位玩家上次發彈幕的時間
    solo: false, // 電腦模式：不連線，只有自己和電腦
    botTimer: null,
    detail: false, // 手機版「詳情」視窗是否開著
    gameNo: 0, // 第幾局（房主每開一局 +1，訪客用來判斷是否換新局）
  };

  /* ---------- 收到房主資料時的檢查（防止格式錯誤或惡意資料弄壞畫面） ---------- */
  const isCamel = (c) => G.CAMELS.includes(c);
  const toInt = (n, min, max) => { n = Math.floor(Number(n)); if (!isFinite(n)) n = min; return Math.max(min, Math.min(max, n)); };
  const toStr = (s, n) => String(s == null ? '' : s).slice(0, n);
  const arr = (a, max) => (Array.isArray(a) ? a.slice(0, max) : []);

  function sanitizeLobby(l) {
    return arr(l, 8).filter((p) => p && typeof p === 'object').map((p) => ({
      id: toStr(p.id, 24), name: cleanName(p.name) || '玩家', online: !!p.online, host: !!p.host, bot: !!p.bot,
    }));
  }

  function sanitizeView(v) {
    if (!v || typeof v !== 'object') return null;
    const players = arr(v.players, 8).filter((p) => p && typeof p === 'object').map((p) => ({
      id: toStr(p.id, 24),
      name: cleanName(p.name) || '玩家',
      money: toInt(p.money, 0, 9999),
      tickets: toInt(p.tickets, 0, 5),
      legBets: arr(p.legBets, 15).filter((b) => b && isCamel(b.camel)).map((b) => ({ camel: b.camel, value: toInt(b.value, 0, 5) })),
      tile: p.tile == null ? null : toInt(p.tile, 2, 16),
      overallUsed: arr(p.overallUsed, 5).filter(isCamel),
      overallCount: toInt(p.overallCount, 0, 5),
    }));
    if (!players.length) return null;
    const stacks = [];
    for (let i = 0; i <= G.TRACK_LEN + 4; i++) stacks.push(arr(v.stacks && v.stacks[i], 5).filter(isCamel));
    const tiles = {};
    if (v.tiles && typeof v.tiles === 'object') {
      for (let pos = 2; pos <= G.TRACK_LEN; pos++) {
        const t = v.tiles[pos];
        if (t && (t.type === 'oasis' || t.type === 'mirage')) tiles[pos] = { owner: toStr(t.owner, 24), type: t.type };
      }
    }
    const legStacks = {};
    G.CAMELS.forEach((c) => { legStacks[c] = arr(v.legStacks && v.legStacks[c], 3).map((x) => toInt(x, 0, 5)); });
    const bet = (b) => ({ playerId: toStr(b && b.playerId, 24), camel: b && isCamel(b.camel) ? b.camel : null });
    const lr = v.lastRoll;
    const lastRoll = lr && isCamel(lr.camel) ? {
      camel: lr.camel, value: toInt(lr.value, 1, 3), by: toStr(lr.by, 24),
      from: toInt(lr.from, 0, 20), to: toInt(lr.to, 0, 20), seq: toInt(lr.seq, 0, 1e9),
    } : null;
    const lg = v.lastLegResult;
    const lastLegResult = lg && isCamel(lg.first) && isCamel(lg.second) ? {
      leg: toInt(lg.leg, 1, 999), first: lg.first, second: lg.second,
      rows: arr(lg.rows, 8).map((x) => ({
        id: toStr(x && x.id, 24), name: cleanName(x && x.name), delta: toInt(x && x.delta, -99, 99),
        details: arr(x && x.details, 15).map((d) => toStr(d, 20)),
      })),
    } : null;
    const fr = v.finalResult;
    const finalResult = fr && isCamel(fr.winner) && isCamel(fr.loser) ? {
      winner: fr.winner, loser: fr.loser,
      standings: arr(fr.standings, 8).map((s) => ({
        id: toStr(s && s.id, 24), name: cleanName(s && s.name), money: toInt(s && s.money, 0, 9999),
        win: arr(s && s.win, 5).map((d) => toStr(d, 20)), lose: arr(s && s.lose, 5).map((d) => toStr(d, 20)),
      })),
    } : null;
    const phase = v.phase === 'ended' && finalResult && finalResult.standings.length ? 'ended' : 'playing';
    return {
      players, stacks, tiles, legStacks, lastRoll, lastLegResult, finalResult, phase,
      diceLeft: arr(v.diceLeft, 5).filter(isCamel),
      rolled: arr(v.rolled, 5).filter((d) => d && isCamel(d.camel)).map((d) => ({ camel: d.camel, value: toInt(d.value, 1, 3) })),
      winBets: arr(v.winBets, 40).map(bet),
      loseBets: arr(v.loseBets, 40).map(bet),
      turn: toInt(v.turn, 0, players.length - 1),
      leg: toInt(v.leg, 1, 999),
      log: arr(v.log, 1000).slice(-200).map((l) => toStr(l, 200)),
      seq: toInt(v.seq, 0, 1e9),
    };
  }

  /* ================= 共用 ================= */
  function toast(msg) {
    const t = $('toast');
    t.textContent = msg;
    t.classList.add('show');
    clearTimeout(toast._t);
    toast._t = setTimeout(() => t.classList.remove('show'), 2200);
  }
  function genCode() {
    return randStr(6, 'ABCDEFGHJKLMNPQRSTUVWXYZ23456789');
  }
  function getName() {
    const n = cleanName($('nameInput').value);
    if (!n) { $('entryMsg').textContent = '請先輸入暱稱'; $('nameInput').focus(); return null; }
    sessionStorage.setItem('dune.name', n);
    return n;
  }
  function inviteUrl(code) {
    const u = new URL(location.href);
    u.search = '?room=' + code;
    u.hash = '';
    return u.toString();
  }
  function setRoomInUrl(code) {
    const u = new URL(location.href);
    if (code) u.searchParams.set('room', code);
    else u.searchParams.delete('room');
    history.replaceState(null, '', u.toString());
  }
  function needPeer() {
    if (typeof Peer === 'undefined') {
      $('entryMsg').textContent = '無法載入連線元件（PeerJS），請確認網路連線後重新整理。';
      return false;
    }
    return true;
  }

  // 和配對伺服器斷線時自動接回，間隔逐漸拉長。已經建立的玩家連線不受影響
  function keepSignalling(peer) {
    let n = 0, timer = null;
    const again = () => {
      timer = null;
      if (S.peer !== peer || peer.destroyed || !peer.disconnected) return;
      try { peer.reconnect(); } catch (e) { /* ignore */ }
    };
    peer.on('open', () => { n = 0; });
    peer.on('disconnected', () => {
      if (peer.destroyed || timer) return;
      timer = setTimeout(again, Math.min(15000, 1000 * 2 ** n++));
    });
    peer._wake = () => { n = 0; clearTimeout(timer); again(); };
  }

  /* ================= 房主 ================= */
  function startHost() {
    const name = getName();
    if (!name || !needPeer()) return;
    S.role = 'host';
    S.solo = false;
    S.myName = name;
    S.room = genCode();
    $('entryMsg').textContent = '建立房間中…';
    openHostPeer(false);
  }

  // resume：重新整理後用原房號重開；這時名單和遊戲已從存檔還原
  function openHostPeer(resume, tries) {
    const peer = new Peer(PREFIX + S.room);
    let opened = false;
    S.peer = peer;
    keepSignalling(peer);
    peer.on('open', () => {
      // 每次接回配對伺服器都會觸發 open，只有第一次才初始化，否則會把玩家名單清空
      if (opened || S.peer !== peer) return;
      opened = true;
      S.reopening = false;
      if (!resume) S.lobby = [{ id: myId, name: S.myName, online: true, host: true }];
      setRoomInUrl(S.room);
      sessionStorage.setItem('dune.hostRoom', S.room);
      showRoom();
      broadcast();
    });
    peer.on('connection', (conn) => {
      conn._rate = { start: Date.now(), n: 0 };
      conn.on('data', (msg) => {
        const r = conn._rate, now = Date.now();
        conn._seen = now;
        if (now - r.start > RATE_WINDOW) { r.start = now; r.n = 0; }
        if (++r.n > RATE_MAX) return; // 訊息太多，丟棄
        try { hostOnData(conn, msg); } catch (e) { console.warn('bad message', e); }
      });
      conn.on('close', () => hostOnClose(conn));
      conn.on('error', () => hostOnClose(conn));
      // 10 秒內沒有完成加入的連線直接關閉
      setTimeout(() => { if (!S.conns.has(conn)) { try { conn.close(); } catch (e) { /* ignore */ } } }, 10000);
    });
    peer.on('error', (err) => {
      if (S.peer !== peer || err.type === 'peer-unavailable') return;
      if (opened) return; // 已開房：交給 keepSignalling 處理，不打擾玩家
      if (resume) {
        // 伺服器可能還留著重新整理前的連線，稍等再用同一個房號試
        if (!peer.destroyed && err.type !== 'unavailable-id') return;
        const n = (tries || 0) + 1;
        peer.destroy();
        if (n > 30) { S.reopening = false; render(); toast('無法重新開啟房間，請檢查網路後重新整理'); return; }
        setTimeout(() => { if (S.peer === peer) openHostPeer(true, n); }, 4000);
        return;
      }
      if (err.type === 'unavailable-id') { peer.destroy(); startHost(); return; }
      $('entryMsg').textContent = '連線錯誤：' + err.type;
      toast('連線錯誤：' + err.type);
    });
  }

  /* ---------- 房主存檔 ---------- */
  function saveHost() {
    try {
      sessionStorage.setItem(SAVE_KEY, JSON.stringify({
        at: Date.now(), id: myId, name: S.myName, room: S.room, solo: S.solo,
        lobby: S.lobby, game: S.game, gameNo: S.gameNo, tokens: S.tokens,
      }));
    } catch (e) { /* 空間不足等情況：不影響遊戲進行 */ }
  }

  function clearSave() { sessionStorage.removeItem(SAVE_KEY); }

  function resumeHost(roomParam) {
    let d = null;
    try { d = JSON.parse(sessionStorage.getItem(SAVE_KEY)); } catch (e) { /* ignore */ }
    if (!d || d.id !== myId || !Array.isArray(d.lobby) || Date.now() - d.at > SAVE_MAX_AGE) return false;
    if (d.solo ? roomParam : d.room !== roomParam) return false; // 網址是別的房間
    if (!d.solo && !needPeer()) return false;
    S.role = 'host';
    S.solo = !!d.solo;
    S.myName = d.name;
    S.room = d.room;
    S.tokens = d.tokens || {};
    S.gameNo = d.gameNo;
    S.game = d.game;
    // 遊戲中保留所有人、等他們連回來；還沒開始就讓他們重新加入
    S.lobby = d.lobby.filter((p) => S.game || p.host || p.bot).map((p) => ({ ...p, online: !!(p.host || p.bot) }));
    if (S.game) {
      S.shownLeg = S.game.leg - 1;
      S.animSeq = S.game.lastRoll ? S.game.lastRoll.seq : 0;
    }
    S.reopening = !S.solo;
    showRoom();
    broadcast();
    if (!S.solo) openHostPeer(true);
    return true;
  }

  // 清掉沒反應的訪客。自己的頁面剛從休眠醒來時，先給大家一點時間
  let lastSweep = Date.now();
  function hostSweep() {
    const now = Date.now(), slept = now - lastSweep > PING_EVERY * 2;
    lastSweep = now;
    for (const conn of [...S.conns.keys()]) {
      if (slept) conn._seen = now;
      else if (now - conn._seen > HOST_STALE) {
        hostOnClose(conn);
        try { conn.close(); } catch (e) { /* ignore */ }
      }
    }
  }

  /* ---------- 電腦玩家（由房主這一端代為出招） ---------- */
  function startSolo() {
    const name = getName();
    if (!name) return;
    dropConn(); // 取消還在進行中的連線
    const old = S.peer;
    S.peer = null;
    if (old) old.destroy();
    S.role = 'host';
    S.solo = true;
    S.disconnected = false;
    S.myName = name;
    S.room = '';
    S.lobby = [{ id: myId, name, online: true, host: true }];
    $('entryMsg').textContent = '';
    setRoomInUrl('');
    for (let i = 0; i < 3; i++) addBot();
    showRoom();
    broadcast();
  }

  function addBot() {
    if (S.role !== 'host' || S.game || S.lobby.length >= MAX_PLAYERS) return;
    let n = 1;
    while (S.lobby.some((p) => p.name === '電腦' + n)) n++;
    S.lobby.push({ id: 'b' + randStr(12), name: '電腦' + n, online: true, host: false, bot: true });
  }

  function removeBot(id) {
    if (S.role !== 'host' || S.game) return;
    S.lobby = S.lobby.filter((p) => !(p.bot && p.id === id));
    broadcast();
  }

  function currentBot() {
    if (S.role !== 'host' || !S.game || S.game.phase !== 'playing') return null;
    const id = S.game.players[S.game.turn].id;
    return S.lobby.find((p) => p.id === id && p.bot) || null;
  }

  function scheduleBot() {
    if (S.botTimer || !currentBot()) return;
    S.botTimer = setTimeout(() => {
      S.botTimer = null;
      const bot = currentBot();
      if (!bot) return;
      // 單人時，等玩家看完結算或詳情再繼續
      if (S.solo && !$('modal').classList.contains('hidden')) { scheduleBot(); return; }
      hostApply(bot.id, G.randomAction(S.game, bot.id));
    }, BOT_DELAY);
  }

  function hostOnData(conn, msg) {
    if (!msg || typeof msg !== 'object') return;
    if (msg.type === 'join') {
      const reject = (reason) => {
        try { conn.send({ type: 'reject', reason }); } catch (e) { /* ignore */ }
        setTimeout(() => { try { conn.close(); } catch (e) { /* ignore */ } }, 300);
      };
      const id = typeof msg.id === 'string' && /^p[a-z0-9]{8,16}$/.test(msg.id) ? msg.id : '';
      const name = cleanName(msg.name) || '玩家';
      if (!id) return reject('身分資料無效，請重新整理頁面');
      if (S.conns.has(conn)) return; // 已加入
      const existing = S.lobby.find((p) => p.id === id);
      // 重連必須帶著當初房主發的憑證，避免別人冒用玩家身分
      if (existing && (existing.host || typeof msg.token !== 'string' || msg.token !== S.tokens[id])) {
        return reject('這個玩家身分已在房間中');
      }
      if (S.game && !existing) return reject('遊戲已經開始，無法加入新玩家');
      if (!existing && S.lobby.length >= MAX_PLAYERS) return reject('房間已滿（最多 8 人）');
      // 若同一玩家有舊連線，先關掉
      for (const [c, info] of S.conns) {
        if (info.pid === id && c !== conn) { S.conns.delete(c); try { c.close(); } catch (e) { /* ignore */ } }
      }
      if (!S.tokens[id]) S.tokens[id] = randStr(24);
      S.conns.set(conn, { pid: id });
      conn.send({ type: 'welcome', token: S.tokens[id] });
      if (existing) { existing.online = true; if (!S.game) existing.name = name; }
      else S.lobby.push({ id, name, online: true, host: false });
      if (S.game) S.game.log.push((existing ? existing.name : name) + ' 重新連線');
      broadcast();
      return;
    }
    const info = S.conns.get(conn);
    if (!info) return;
    if (msg.type === 'ping') { conn.send({ type: 'pong' }); return; }
    if (msg.type === 'action') {
      const err = hostApply(info.pid, msg.action || {});
      if (err) conn.send({ type: 'error', msg: err });
    } else if (msg.type === 'danmaku') {
      const err = hostDanmaku(info.pid, msg.text);
      if (err) conn.send({ type: 'error', msg: err });
    }
  }

  function hostOnClose(conn) {
    const info = S.conns.get(conn);
    if (!info) return;
    S.conns.delete(conn);
    const still = [...S.conns.values()].some((i) => i.pid === info.pid);
    if (still) return;
    const p = S.lobby.find((x) => x.id === info.pid);
    if (!p) return;
    if (S.game) {
      p.online = false;
      S.game.log.push(p.name + ' 離線了');
    } else {
      S.lobby = S.lobby.filter((x) => x.id !== info.pid);
    }
    broadcast();
  }

  function hostApply(pid, action) {
    if (!S.game) return '遊戲尚未開始';
    if (!action || typeof action !== 'object' || typeof action.type !== 'string') return '無效的行動';
    if (action.type === 'skip') {
      if (pid !== myId) return '只有房主可以跳過';
      const cur = S.game.players[S.game.turn];
      const lp = S.lobby.find((x) => x.id === cur.id);
      if (lp && lp.online) return '該玩家在線上，不能跳過';
    }
    const res = G.applyAction(S.game, pid, action);
    if (!res.ok) return res.error;
    S.game = res.state;
    broadcast();
    return null;
  }

  // 名字由房主依身分填入，訪客無法冒用別人的名字發彈幕
  function hostDanmaku(pid, rawText) {
    const p = S.lobby.find((x) => x.id === pid);
    const text = cleanDanmaku(rawText);
    if (!p || !text) return null;
    const now = performance.now(); // 不受系統時間調整影響
    if (now - (S.danmakuAt[pid] ?? -Infinity) < DANMAKU_HOST_GAP) return '彈幕發太快了，等一下再發';
    S.danmakuAt[pid] = now;
    for (const conn of S.conns.keys()) {
      if (!conn.open) continue;
      try { conn.send({ type: 'danmaku', id: pid, name: p.name, text }); } catch (e) { /* ignore */ }
    }
    showDanmaku(pid, p.name, text);
    return null;
  }

  function hostStart() {
    const players = S.lobby.filter((p) => p.online);
    if (players.length < 2) { $('roomMsg').textContent = '至少需要 2 位玩家'; return; }
    S.lobby = players;
    S.game = G.createGame(players.map((p) => ({ id: p.id, name: p.name })));
    S.gameNo++;
    S.shownLeg = 0;
    S.shownFinal = false;
    broadcast();
  }

  function broadcast() {
    for (const [conn, info] of S.conns) {
      if (!conn.open) continue;
      try {
        conn.send({
          type: 'state', room: S.room, lobby: S.lobby, gameNo: S.gameNo,
          view: S.game ? G.viewFor(S.game, info.pid) : null,
        });
      } catch (e) { /* ignore */ }
    }
    S.view = S.game ? G.viewFor(S.game, myId) : null;
    if (S.lobby.length) saveHost();
    render();
    scheduleBot();
  }

  /* ================= 訪客 ================= */
  function startJoin(codeArg) {
    const name = getName();
    if (!name || !needPeer()) return;
    const code = (codeArg || $('roomInput').value).trim().toUpperCase();
    if (!/^[A-Z0-9]{6}$/.test(code)) { $('entryMsg').textContent = '請輸入 6 碼房號'; return; }
    clearSave();
    S.role = 'guest';
    S.solo = false;
    S.rejected = false;
    S.myName = name;
    S.room = code;
    S.retries = 0;
    $('entryMsg').textContent = '連線中…';
    dropConn();
    openGuestPeer();
  }

  const inRoom = () => S.lobby.length > 0; // 訪客：是否曾經成功進過房間

  function openGuestPeer() {
    const old = S.peer;
    const peer = new Peer();
    S.peer = peer;
    if (old) old.destroy();
    keepSignalling(peer);
    startJoinTimer();
    peer.on('open', () => { if (S.peer === peer && !S.joined && !S.rejected) connectToHost(); });
    peer.on('error', (err) => {
      if (S.peer !== peer || S.joined || S.rejected) return; // 還連著房主時，配對伺服器的問題不影響遊戲
      if (err.type === 'peer-unavailable') {
        connFailed('找不到房間 ' + S.room + '，請確認房號，或房主是否還開著頁面。');
      } else if (peer.destroyed || !inRoom()) connFailed('連線錯誤：' + err.type);
    });
  }

  function dropConn() {
    clearTimeout(S.joinTimer);
    clearTimeout(S.reconnectTimer);
    S.reconnectTimer = null;
    S.joined = false;
    const old = S.conn;
    S.conn = null; // 先清掉，舊連線的 close 事件才不會被當成斷線
    if (old) { try { old.close(); } catch (e) { /* ignore */ } }
  }

  // 連線可能一直沒有任何回應（也沒有錯誤），所以每次嘗試都要有時限
  function startJoinTimer() {
    clearTimeout(S.joinTimer);
    S.joinTimer = setTimeout(() => { if (!S.joined) connFailed('連線逾時，請再試一次。'); }, JOIN_TIMEOUT);
  }

  // 這次連線失敗或中斷：曾經在房間裡就自動重試，否則回到首頁顯示原因
  function connFailed(reason) {
    if (S.role !== 'guest' || S.rejected) return;
    dropConn();
    if (!inRoom()) {
      $('entryMsg').textContent = reason;
      S.role = null;
      if (S.peer) { const p = S.peer; S.peer = null; p.destroy(); }
      return;
    }
    S.disconnected = true;
    if (S.retries < MAX_RETRIES) {
      const delay = RETRY_DELAYS[Math.min(S.retries, RETRY_DELAYS.length - 1)];
      S.retries++;
      S.reconnectTimer = setTimeout(retryNow, delay);
    }
    render();
  }

  function retryNow() {
    clearTimeout(S.reconnectTimer);
    S.reconnectTimer = null;
    if (S.role !== 'guest' || S.joined || S.rejected) return;
    if (!S.peer || S.peer.destroyed) openGuestPeer();
    else if (S.peer.disconnected || !S.peer.open) { startJoinTimer(); S.peer._wake(); } // 接回後 open 事件會繼續
    else connectToHost();
    render();
  }

  function connectToHost() {
    dropConn();
    startJoinTimer();
    const conn = S.peer.connect(PREFIX + S.room, { reliable: true });
    if (!conn) { connFailed('連線失敗，請再試一次。'); return; }
    S.conn = conn;
    conn.on('open', () => {
      if (S.conn !== conn) return;
      conn.send({ type: 'join', id: myId, name: S.myName, token: sessionStorage.getItem('dune.token.' + S.room) || '' });
    });
    conn.on('data', (msg) => {
      if (S.conn !== conn || !msg || typeof msg !== 'object') return;
      conn._seen = Date.now();
      if (msg.type === 'state') {
        if (!S.joined) {
          // 收到房主的狀態才算真正連上
          clearTimeout(S.joinTimer);
          S.joined = true;
          S.retries = 0;
          if (S.disconnected) toast('已重新連上房主');
          S.disconnected = false;
          setRoomInUrl(S.room);
        }
        S.lobby = sanitizeLobby(msg.lobby);
        S.view = sanitizeView(msg.view);
        const gameNo = toInt(msg.gameNo, 0, 1e9);
        if (!S.view || gameNo !== S.gameNo) {
          // 換新局：清掉上一局的結算紀錄，並關閉還開著的結算視窗
          S.gameNo = gameNo;
          S.shownLeg = 0;
          S.shownFinal = false;
          S.animSeq = 0;
          closeModal();
        }
        showRoom();
        try { render(); } catch (e) { console.warn('render failed', e); }
      } else if (msg.type === 'welcome') {
        if (typeof msg.token === 'string' && /^[a-z0-9]{8,64}$/.test(msg.token)) sessionStorage.setItem('dune.token.' + S.room, msg.token);
      } else if (msg.type === 'danmaku') {
        showDanmaku(toStr(msg.id, 24), cleanName(msg.name) || '玩家', cleanDanmaku(msg.text));
      } else if (msg.type === 'error') {
        toast(toStr(msg.msg, 80));
      } else if (msg.type === 'reject') {
        $('entryMsg').textContent = toStr(msg.reason, 80);
        dropConn();
        S.role = null;
        S.rejected = true;
        S.disconnected = false;
        S.view = null;
        S.lobby = [];
        render();
        showEntry();
      }
    });
    const lost = () => { if (S.conn === conn) connFailed('與房主的連線中斷，請再試一次。'); };
    conn.on('close', lost);
    conn.on('error', lost);
  }

  /* ---------- 定期確認對方還在 ---------- */
  let lastBeat = Date.now();
  function guestBeat() {
    const now = Date.now(), slept = now - lastBeat > PING_EVERY * 2;
    lastBeat = now;
    const conn = S.conn;
    if (!S.joined || !conn) return;
    if (now - conn._seen > GUEST_STALE) {
      if (!slept) { connFailed(''); return; }
      conn._seen = now - GUEST_STALE + PING_EVERY; // 剛從休眠醒來：再給一次報到的機會
    }
    if (conn.open) { try { conn.send({ type: 'ping' }); } catch (e) { /* ignore */ } }
  }
  setInterval(() => {
    if (S.role === 'host' && !S.solo) hostSweep();
    else if (S.role === 'guest') guestBeat();
  }, PING_EVERY);

  // 切回頁面或網路恢復時，立刻確認連線，不用等下一次重試
  function wakeUp() {
    if (!S.role || S.solo) return;
    if (S.role === 'guest' && S.disconnected) { if (S.reconnectTimer || S.retries >= MAX_RETRIES) { S.retries = 0; retryNow(); } return; }
    if (S.role === 'guest') guestBeat();
    if (S.peer && S.peer.disconnected && !S.peer.destroyed && S.peer._wake) S.peer._wake();
  }

  // 離開房間：清掉存檔，回到首頁
  function leaveRoom() {
    const text = S.role === 'host' ? (S.solo ? '確定離開？這一局不會保留。' : '確定離開？你是房主，離開後這個房間就會結束。') : '確定離開房間？';
    if (!confirm(text)) return;
    S.leaving = true;
    clearSave();
    const u = new URL(location.href);
    u.search = '';
    u.hash = '';
    location.href = u.toString();
  }

  /* ================= 行動 ================= */
  function act(action) {
    S.tileMode = null; // 先清掉，房主端才不會在重畫後還亮著
    if (S.role === 'host') {
      const err = hostApply(myId, action);
      if (err) toast(err);
    } else if (S.conn && S.conn.open) {
      S.conn.send({ type: 'action', action });
    } else toast('尚未連上房主');
  }

  /* ================= 彈幕 ================= */
  let danmakuOn = localStorage.getItem('dune.danmaku') !== 'off';
  let danmakuSentAt = -Infinity;
  let laneFreeAt = []; // 每條軌道何時可以放下一則

  function sendDanmaku() {
    const input = $('danmakuInput');
    const text = cleanDanmaku(input.value);
    if (!text) { input.value = ''; return; }
    const now = performance.now();
    if (now - danmakuSentAt < DANMAKU_COOLDOWN) { toast('彈幕發太快了，等一下再發'); return; }
    if (S.role === 'host') {
      const err = hostDanmaku(myId, text);
      if (err) { toast(err); return; }
    } else if (S.conn && S.conn.open) {
      S.conn.send({ type: 'danmaku', text });
    } else { toast('尚未連上房主'); return; }
    danmakuSentAt = now;
    input.value = '';
    if (!danmakuOn) setDanmakuOn(true); // 自己發了就打開，不然會看不到
  }

  /* ---------- 語音唸彈幕（用瀏覽器內建語音，每個人自己開關） ---------- */
  const synth = window.speechSynthesis && window.SpeechSynthesisUtterance ? window.speechSynthesis : null;
  let voiceOn = !!synth && localStorage.getItem('dune.voice') === 'on';
  let voiceQueue = [];
  let speaking = null; // 正在唸的那一則；保留參照，避免被回收後收不到結束事件
  let voiceTimer = null;

  function chineseVoice() {
    const norm = (v) => v.lang.replace('_', '-').toLowerCase();
    const all = synth.getVoices();
    return all.find((v) => norm(v) === 'zh-tw') || all.find((v) => /^(zh|cmn)/.test(norm(v))) || null;
  }

  function speakNext() {
    if (speaking || !voiceOn) return;
    const now = performance.now();
    voiceQueue = voiceQueue.filter((q) => now - q.at < VOICE_STALE);
    const item = voiceQueue.shift();
    if (!item) return;
    const u = new SpeechSynthesisUtterance(item.text);
    const voice = chineseVoice();
    u.lang = 'zh-TW';
    if (voice) { u.voice = voice; u.lang = voice.lang; }
    u.rate = 1.1;
    speaking = u;
    const done = () => {
      if (speaking !== u) return;
      clearTimeout(voiceTimer);
      speaking = null;
      speakNext();
    };
    u.onend = done;
    u.onerror = done;
    // 有些瀏覽器偶爾不會回報唸完，逾時就跳下一則
    voiceTimer = setTimeout(() => { if (speaking === u) { synth.cancel(); done(); } }, 15000);
    synth.speak(u);
  }

  function say(text) {
    if (!voiceOn) return;
    voiceQueue.push({ text, at: performance.now() });
    if (voiceQueue.length > VOICE_QUEUE) voiceQueue.shift();
    speakNext();
  }

  function stopVoice() {
    voiceQueue = [];
    speaking = null;
    clearTimeout(voiceTimer);
    if (synth) synth.cancel();
  }

  function setVoiceOn(on, announce) {
    voiceOn = on && !!synth;
    localStorage.setItem('dune.voice', voiceOn ? 'on' : 'off');
    const b = $('voiceToggle');
    b.classList.toggle('hidden', !synth);
    b.textContent = voiceOn ? '🔊' : '🔇';
    b.title = voiceOn ? '語音唸彈幕：開' : '語音唸彈幕：關';
    b.setAttribute('aria-label', '語音唸彈幕');
    b.setAttribute('aria-pressed', String(voiceOn));
    if (!voiceOn) stopVoice();
    if (!announce) return;
    toast(b.title);
    // 手機要在點擊當下先發聲一次，之後才准許自動唸
    if (voiceOn) say('語音已開啟');
  }

  function showDanmaku(pid, name, text) {
    if (danmakuOn && text && pid !== myId) say(name + '說：' + text);
    const layer = $('danmakuLayer');
    if (!danmakuOn || !text || layer.childElementCount >= DANMAKU_ACTIVE) return;
    const el = document.createElement('div');
    el.className = 'danmaku' + (pid === myId ? ' mine' : '');
    const who = document.createElement('b');
    who.textContent = name + '：';
    el.append(who, text);
    layer.appendChild(el);

    // 選最早空出來的軌道；全滿時排隊，等前一則的尾巴進場後再出發
    const now = performance.now();
    const lanes = Math.max(1, Math.floor(layer.clientHeight / DANMAKU_LANE));
    let lane = 0;
    for (let i = 0; i < lanes; i++) {
      const free = laneFreeAt[i] || 0;
      if (free <= now) { lane = i; break; }
      if (free < laneFreeAt[lane]) lane = i;
    }
    const delay = Math.max(0, (laneFreeAt[lane] || 0) - now);
    el.style.top = lane * DANMAKU_LANE + 'px';

    const W = layer.clientWidth, w = el.offsetWidth;
    let anim;
    if (matchMedia('(prefers-reduced-motion: reduce)').matches) {
      // 系統設定減少動態時，改為原地淡入淡出
      el.style.left = Math.max(0, (W - w) / 2) + 'px';
      anim = el.animate([{ opacity: 0 }, { opacity: 1, offset: 0.1 }, { opacity: 1, offset: 0.9 }, { opacity: 0 }],
        { duration: 4000, delay, fill: 'both' });
      laneFreeAt[lane] = now + delay + 4000;
    } else {
      // 所有彈幕速度相同，同一軌道才不會追撞
      const speed = Math.max(80, W / 7); // px／秒
      anim = el.animate([{ transform: 'translateX(' + W + 'px)' }, { transform: 'translateX(' + -w + 'px)' }],
        { duration: (W + w) / speed * 1000, delay, fill: 'both' });
      laneFreeAt[lane] = now + delay + (w + 40) / speed * 1000;
    }
    anim.onfinish = () => el.remove();
  }

  function setDanmakuOn(on) {
    danmakuOn = on;
    localStorage.setItem('dune.danmaku', on ? 'on' : 'off');
    if (!on) { $('danmakuLayer').textContent = ''; laneFreeAt = []; stopVoice(); }
    $('danmakuToggle').textContent = on ? '彈幕：開' : '彈幕：關';
    $('danmakuToggle').setAttribute('aria-pressed', String(on));
  }

  // 手機鍵盤彈出時，瀏覽器只縮小「看得到的範圍」，固定定位的元素會跑到畫面外。
  // 這裡把可見範圍寫進 CSS 變數，讓彈幕和輸入列都留在鍵盤上方。
  function syncViewport() {
    const vv = window.visualViewport;
    if (!vv) return;
    const covered = window.innerHeight - vv.height;
    const open = document.activeElement === $('danmakuInput') && vv.scale < 1.05 && covered > 80;
    const st = document.documentElement.style;
    document.body.classList.toggle('kb-open', open);
    st.setProperty('--vv-top', (open ? Math.max(0, vv.offsetTop) : 0) + 'px');
    st.setProperty('--vv-h', (open ? vv.height : window.innerHeight) + 'px');
    st.setProperty('--kb', (open ? Math.max(0, covered - vv.offsetTop) : 0) + 'px');
  }

  /* ================= 畫面 ================= */
  function showEntry() { $('entry').classList.remove('hidden'); $('room').classList.add('hidden'); }
  function showRoom() {
    $('entry').classList.add('hidden');
    $('room').classList.remove('hidden');
    $('roomTitle').textContent = S.solo ? '電腦模式' : '房間';
    $('roomCode').textContent = S.room;
    $('roomCode').classList.toggle('hidden', S.solo);
    $('inviteBox').classList.toggle('hidden', S.solo);
    if (S.solo) return;
    $('inviteLink').value = inviteUrl(S.room);
  }

  function camelSVG(color, extraClass) {
    const fill = COLORS[color];
    return '<div class="camel ' + (extraClass || '') + '" title="' + G.cname(color) + '"><svg viewBox="0 0 64 44" aria-hidden="true">' +
      '<g stroke="#3b2a1a" stroke-width="2" stroke-linecap="round">' +
      '<line x1="16" y1="30" x2="15" y2="41"/><line x1="22" y1="30" x2="23" y2="41"/>' +
      '<line x1="40" y1="30" x2="39" y2="41"/><line x1="46" y1="30" x2="47" y2="41"/></g>' +
      '<path d="M8 25 Q8 15 17 14 Q21 4 28 9 Q31 12 34 9 Q40 4 43 14 L46 15 Q48 7 53 6 Q60 6 60 12 L60 15 L55 16 Q53 22 50 29 Q48 32 44 32 L14 32 Q8 32 8 25Z" ' +
      'fill="' + fill + '" stroke="#3b2a1a" stroke-width="2" stroke-linejoin="round"/>' +
      '<path d="M8 22 Q3 22 4 30" fill="none" stroke="#3b2a1a" stroke-width="2" stroke-linecap="round"/>' +
      '<circle cx="55" cy="10" r="1.6" fill="#3b2a1a"/></svg></div>';
  }

  function cellGridPos(pos) {
    if (pos === 0) return [1, 1];            // 起點
    if (pos >= 17) return [2, 1];            // 終點
    if (pos <= 8) return [1, pos + 1];
    return [2, 18 - pos];
  }

  function renderTrack(v) {
    const track = $('track');
    const canPlace = S.tileMode && isMyTurn(v) ? new Set(G.validTilePositions(v, myId)) : new Set();
    const lr = v.lastRoll;
    let movedSet = new Set();
    if (lr && lr.seq !== S.animSeq) {
      const dest = v.stacks[lr.to] || [];
      const i = dest.indexOf(lr.camel);
      if (i >= 0) movedSet = new Set(dest.slice(i));
      if (dest.length && i < 0) movedSet.add(lr.camel);
      S.animSeq = lr.seq;
    }
    let html = '';
    const startStyle = 'grid-row:1;grid-column:1';
    html += '<div class="cell start" style="' + startStyle + '">起點 ➜</div>';
    for (let pos = 1; pos <= 16; pos++) {
      const [r, c] = cellGridPos(pos);
      const cls = ['cell'];
      if (canPlace.has(pos)) cls.push('can-place');
      const gaps = Math.max(1, v.stacks[pos].length - 1); // 疊了幾層，給 CSS 算重疊量
      let inner = '<span class="num">' + pos + '</span>';
      for (const camel of v.stacks[pos]) inner += camelSVG(camel, movedSet.has(camel) ? 'moved' : '');
      const t = v.tiles[pos];
      if (t) {
        const owner = v.players.find((p) => p.id === t.owner);
        inner += '<div class="tile-marker ' + t.type + '">' + (t.type === 'oasis' ? '<span>綠洲</span><span>+1</span>' : '<span>蜃樓</span><span>−1</span>') +
          '<small>' + esc(owner ? owner.name : '') + '</small></div>';
      }
      html += '<div class="' + cls.join(' ') + '" data-pos="' + pos + '" style="--gaps:' + gaps + ';grid-row:' + r + ';grid-column:' + c + '">' + inner + '</div>';
    }
    const finGaps = Math.max(1, v.stacks.slice(17).reduce((n, s) => n + s.length, 0) - 1);
    let fin = '<span class="num">終點</span>';
    for (let p = 17; p < v.stacks.length; p++) for (const camel of v.stacks[p]) fin += camelSVG(camel, movedSet.has(camel) ? 'moved' : '');
    html += '<div class="cell finish" style="--gaps:' + finGaps + ';grid-row:2;grid-column:1">' + fin + '</div>';
    track.innerHTML = html;
  }

  function isMyTurn(v) {
    return v && v.phase === 'playing' && v.players[v.turn] && v.players[v.turn].id === myId && !S.disconnected;
  }

  function renderGame() {
    const v = S.view;
    const me = v.players.find((p) => p.id === myId);
    const mine = isMyTurn(v);
    const cur = v.players[v.turn];

    // 狀態列
    $('statusbar').textContent = (S.solo ? '電腦模式' : '房號 ' + S.room) + ' · 第 ' + v.leg + ' 賽段' + (S.disconnected ? ' · ⚠ 連線中斷' : '');

    // 回合提示
    const banner = $('turnBanner');
    if (v.phase === 'ended') {
      banner.textContent = '🏁 比賽結束！贏家：' + G.winnerNames(v.finalResult.standings);
      banner.className = 'turn-banner';
    } else if (mine) {
      banner.textContent = '輪到你了！' + (S.tileMode ? '（請點亮起的格子放' + (S.tileMode === 'oasis' ? '綠洲' : '蜃樓') + '）' : '選一個行動');
      banner.className = 'turn-banner mine';
    } else {
      banner.textContent = '輪到 ' + cur.name + (S.disconnected ? '（你目前斷線中）' : '');
      banner.className = 'turn-banner';
    }

    renderTrack(v);

    // 擲骰結果
    const fx = $('rollFx');
    if (v.lastRoll) {
      const by = v.players.find((p) => p.id === v.lastRoll.by);
      fx.innerHTML = '<div class="die big bg-' + v.lastRoll.camel + '">' + v.lastRoll.value + '</div><div>' +
        esc(by ? by.name : '') + ' 擲出 ' + G.cname(v.lastRoll.camel) + ' ' + v.lastRoll.value + ' 點</div>';
    } else {
      fx.innerHTML = '<div>' + esc(v.log[v.log.length - 1] || '') + '</div>';
    }

    // 賽段下注
    $('legBets').innerHTML = G.CAMELS.map((c) => {
      const st = v.legStacks[c];
      return '<button class="bet-card bg-' + c + '" data-leg="' + c + '"' + (mine && st.length ? '' : ' disabled') + '>' +
        (st.length ? st[0] : '—') + '<small>' + G.CAMEL_NAMES[c] + '·剩' + st.length + '</small></button>';
    }).join('');

    // 金字塔
    $('diceLeft').textContent = '（剩 ' + v.diceLeft.length + ' 顆骰子）';
    let dice = v.rolled.map((d) => '<div class="die bg-' + d.camel + '" title="' + G.cname(d.camel) + '">' + d.value + '</div>').join('');
    for (let i = 0; i < v.diceLeft.length; i++) dice += '<div class="die ghost"></div>';
    $('rolledDice').innerHTML = dice;
    $('rollBtn').disabled = !mine;

    // 沙漠板
    $('oasisBtn').disabled = $('mirageBtn').disabled = !mine;
    $('oasisBtn').classList.toggle('active', S.tileMode === 'oasis');
    $('mirageBtn').classList.toggle('active', S.tileMode === 'mirage');

    // 總下注
    const used = me ? me.overallUsed : [];
    let og = '<div></div>' + G.CAMELS.map((c) => '<div class="swatch bg-' + c + '" title="' + G.cname(c) + '"></div>').join('');
    for (const [kind, label] of [['win', '冠軍'], ['lose', '墊底']]) {
      const bets = kind === 'win' ? v.winBets : v.loseBets;
      const mineHere = bets.filter((b) => b.playerId === myId).map((b) => b.camel);
      og += '<div class="ov-label"><span class="only-m">總</span>' + label + '<small class="only-m">已押 ' + bets.length + ' 張</small></div>' + G.CAMELS.map((c) =>
        '<button class="btn" data-overall="' + kind + '" data-camel="' + c + '"' + (mine && !used.includes(c) ? '' : ' disabled') + '>' +
        (mineHere.includes(c) ? '✓' : used.includes(c) ? '—' : '押') + '</button>').join('');
    }
    const myBets = [];
    v.winBets.forEach((b) => { if (b.playerId === myId && b.camel) myBets.push('冠軍：' + G.cname(b.camel)); });
    v.loseBets.forEach((b) => { if (b.playerId === myId && b.camel) myBets.push('墊底：' + G.cname(b.camel)); });
    og += '<div class="ov-note" style="grid-column:1/-1;font-weight:400;color:var(--muted)">我的總下注：' + (myBets.length ? myBets.join('、') : '尚無') +
      '　｜　冠軍卡 ' + v.winBets.length + ' 張、墊底卡 ' + v.loseBets.length + ' 張</div>';
    $('overallBets').innerHTML = og;

    // 玩家
    $('players').innerHTML = playersHtml(v);
    $('players').classList.toggle('many', v.players.length > 4);
    const curLobby = S.lobby.find((x) => cur && x.id === cur.id);
    $('skipBtn').classList.toggle('hidden', !(S.role === 'host' && v.phase === 'playing' && curLobby && !curLobby.online));

    // 紀錄
    const log = $('log');
    log.innerHTML = logHtml(v);
    log.scrollTop = log.scrollHeight;
    if (S.detail) showDetail(v);

    // 結算視窗
    if (v.phase === 'ended' && !S.shownFinal) {
      S.shownFinal = true;
      showFinal(v);
    } else if (v.lastLegResult && v.lastLegResult.leg > S.shownLeg && v.phase === 'playing') {
      S.shownLeg = v.lastLegResult.leg;
      showLegResult(v.lastLegResult);
    }
  }

  const logHtml = (v) => v.log.slice(-80).map((l) => '<li>' + esc(l) + '</li>').join('');

  function playersHtml(v) {
    return v.players.map((p, i) => {
      const lp = S.lobby.find((x) => x.id === p.id);
      const online = lp ? lp.online : true;
      const cls = ['player'];
      if (i === v.turn && v.phase === 'playing') cls.push('turn');
      if (!online) cls.push('offline');
      const bets = p.legBets.map((b) => '<span class="chip bg-' + b.camel + '">' + b.value + '</span>').join('');
      return '<div class="' + cls.join(' ') + '"><div class="top"><span class="who">' + esc(p.name) +
        (p.id === myId ? ' <span class="tag">你</span>' : '') + (lp && lp.host ? ' <span class="tag host">房主</span>' : '') +
        (!online ? ' <span class="tag">離線</span>' : '') + '</span><span class="money">' + p.money + '</span></div>' +
        '<div class="meta"><span class="meta-text">金字塔票×' + p.tickets + (p.tile ? '　沙漠板@' + p.tile : '') + '　總下注 ' + (p.overallCount || 0) + ' 張' +
        (bets ? '　賽段：' : '') + '</span>' + bets + '</div></div>';
    }).join('');
  }

  // 手機版：玩家完整資訊與紀錄放在這個視窗，主畫面才不用捲動
  function showDetail(v) {
    S.detail = true;
    $('modalBody').innerHTML = '<h3>玩家</h3><div class="players">' + playersHtml(v) + '</div>' +
      '<h3 class="detail-log">紀錄</h3><ol class="log">' + logHtml(v) + '</ol><button class="btn wide" data-leave>離開房間</button>';
    $('modal').classList.remove('hidden');
    const log = $('modalBody').querySelector('.log');
    log.scrollTop = log.scrollHeight;
  }
  function closeModal() { S.detail = false; $('modal').classList.add('hidden'); }

  const fmt = (n) => '<span class="' + (n > 0 ? 'pos' : n < 0 ? 'neg' : '') + '">' + (n > 0 ? '+' : '') + n + '</span>';

  function showLegResult(r) {
    S.detail = false;
    $('modalBody').innerHTML = '<h2>第 ' + r.leg + ' 賽段結算</h2><p>第一名：' + G.cname(r.first) + '　第二名：' + G.cname(r.second) + '</p>' +
      '<table><tr><th>玩家</th><th>下注牌</th><th>變化</th></tr>' +
      r.rows.map((x) => '<tr><td>' + esc(x.name) + '</td><td>' + (esc(x.details.join('、')) || '—') + '</td><td>' + fmt(x.delta) + '</td></tr>').join('') +
      '</table><p class="sub">下注牌、金字塔票與沙漠板已收回，骰子放回金字塔。</p>';
    $('modal').classList.remove('hidden');
  }

  function showFinal(v) {
    S.detail = false;
    const f = v.finalResult;
    const leg = v.lastLegResult;
    let html = '<h2>🏁 比賽結束</h2><p>總冠軍：' + G.cname(f.winner) + '　總墊底：' + G.cname(f.loser) + '</p>';
    if (leg) html += '<p class="sub">最後賽段：' + leg.rows.map((x) => esc(x.name) + ' ' + (x.delta > 0 ? '+' : '') + x.delta).join('、') + '</p>';
    html += '<table><tr><th>名次</th><th>玩家</th><th>總冠軍</th><th>總墊底</th><th>金額</th></tr>' +
      f.standings.map((s) => '<tr><td>' + (1 + f.standings.filter((x) => x.money > s.money).length) + '</td><td>' + esc(s.name) + '</td><td>' + (esc(s.win.join('、')) || '—') +
        '</td><td>' + (esc(s.lose.join('、')) || '—') + '</td><td><b>' + toInt(s.money, 0, 9999) + '</b></td></tr>').join('') + '</table>';
    if (S.role === 'host') html += '<button id="againBtn" class="btn wide">再玩一局（同一批在線玩家）</button>';
    else html += '<p class="sub">等房主開新的一局…</p>';
    $('modalBody').innerHTML = html;
    $('modal').classList.remove('hidden');
    const again = $('againBtn');
    if (again) again.onclick = () => { closeModal(); hostStart(); };
  }

  function renderLobby() {
    $('lobbyPlayers').innerHTML = S.lobby.map((p) => '<li><span>' + esc(p.name) + (p.id === myId ? '（你）' : '') + '</span><span>' +
      (p.host ? '房主' : p.bot ? (S.role === 'host' ? '<button class="btn bot-del" data-bot="' + esc(p.id) + '">移除</button>' : '電腦') : '') + '</span></li>').join('');
    const isHost = S.role === 'host';
    $('addBotBtn').classList.toggle('hidden', !isHost);
    $('addBotBtn').disabled = S.lobby.length >= MAX_PLAYERS;
    $('startBtn').classList.toggle('hidden', !isHost);
    $('startBtn').disabled = S.lobby.length < 2;
    $('roomMsg').textContent = isHost
      ? (S.lobby.length < 2 ? (S.solo ? '至少要有 1 個電腦玩家' : '等待朋友加入，或加入電腦…（至少 2 人）') : '人數到齊就可以開始！')
      : (S.disconnected ? '與房主斷線，重新連線中…' : '等待房主開始遊戲…');
    $('statusbar').textContent = S.solo ? '電腦模式' : S.room ? '房號 ' + S.room + ' · ' + S.lobby.length + ' 人' : '';
  }

  function renderNetBar() {
    const show = S.reopening || S.disconnected;
    $('netBar').classList.toggle('hidden', !show);
    if (!show) return;
    const gaveUp = !S.reopening && !S.reconnectTimer && S.retries >= MAX_RETRIES && !S.conn;
    $('netMsg').textContent = S.reopening ? '正在重新開啟房間…' : gaveUp ? '連不上房主，請確認房主還開著頁面' : '與房主斷線，重連中…' + (S.retries ? '（第 ' + S.retries + ' 次）' : '');
    $('reconnectBtn').classList.toggle('hidden', S.reopening);
  }

  function render() {
    const chat = S.lobby.length > 0 && !S.solo; // 單人時沒有人可以聊，不顯示彈幕列
    $('danmakuBar').classList.toggle('hidden', !chat);
    document.body.classList.toggle('has-danmaku', chat);
    renderNetBar();
    document.body.classList.toggle('in-game', !!S.view);
    if (S.view) {
      $('lobby').classList.add('hidden');
      $('game').classList.remove('hidden');
      renderGame();
    } else {
      $('game').classList.add('hidden');
      $('lobby').classList.remove('hidden');
      if (S.room || S.solo) renderLobby();
    }
  }

  /* ================= 事件 ================= */
  $('hostBtn').onclick = startHost;
  $('soloBtn').onclick = startSolo;
  $('reconnectBtn').onclick = () => { S.retries = 0; retryNow(); };
  document.addEventListener('click', (e) => { if (e.target.closest('[data-leave]')) leaveRoom(); });
  document.addEventListener('visibilitychange', () => { if (!document.hidden) wakeUp(); });
  window.addEventListener('online', wakeUp);
  $('addBotBtn').onclick = () => { addBot(); broadcast(); };
  $('lobbyPlayers').onclick = (e) => { const b = e.target.closest('[data-bot]'); if (b) removeBot(b.dataset.bot); };
  $('detailBtn').onclick = () => { if (S.view) showDetail(S.view); };
  $('joinBtn').onclick = () => startJoin();
  $('roomInput').addEventListener('keydown', (e) => { if (e.key === 'Enter') startJoin(); });
  $('startBtn').onclick = hostStart;
  $('copyBtn').onclick = () => {
    const inp = $('inviteLink');
    inp.select();
    (navigator.clipboard ? navigator.clipboard.writeText(inp.value) : Promise.reject()).then(
      () => toast('已複製邀請連結'),
      () => { document.execCommand('copy'); toast('已複製邀請連結'); }
    );
  };
  $('rollBtn').onclick = () => act({ type: 'roll' });
  $('skipBtn').onclick = () => act({ type: 'skip' });
  function pickTile(type) {
    S.tileMode = S.tileMode === type ? null : type;
    render();
    // 手機上賽道可能在畫面外，捲回來讓玩家點格子
    if (S.tileMode) $('track').scrollIntoView({ block: 'nearest', behavior: 'smooth' });
  }
  $('oasisBtn').onclick = () => pickTile('oasis');
  $('mirageBtn').onclick = () => pickTile('mirage');
  $('legBets').onclick = (e) => { const b = e.target.closest('[data-leg]'); if (b && !b.disabled) act({ type: 'legBet', camel: b.dataset.leg }); };
  $('overallBets').onclick = (e) => {
    const b = e.target.closest('[data-overall]');
    if (!b || b.disabled) return;
    const kind = b.dataset.overall, camel = b.dataset.camel;
    if (confirm('確定押 ' + G.cname(camel) + ' 為總' + (kind === 'win' ? '冠軍' : '墊底') + '？這個顏色之後就不能再押。')) act({ type: 'overall', kind, camel });
  };
  $('track').onclick = (e) => {
    const c = e.target.closest('.can-place');
    if (c && S.tileMode) act({ type: 'tile', pos: +c.dataset.pos, tileType: S.tileMode });
  };
  $('danmakuSend').onclick = sendDanmaku;
  // 按「發送」時不要讓輸入框失焦，鍵盤才不會收起來，可以連續發
  $('danmakuSend').addEventListener('mousedown', (e) => e.preventDefault());
  $('danmakuInput').addEventListener('focus', syncViewport);
  $('danmakuInput').addEventListener('blur', syncViewport);
  window.addEventListener('resize', syncViewport);
  if (window.visualViewport) {
    window.visualViewport.addEventListener('resize', syncViewport);
    window.visualViewport.addEventListener('scroll', syncViewport);
  }
  $('danmakuInput').addEventListener('keydown', (e) => {
    // 注音等輸入法選字時的 Enter 不算送出（Safari 用 keyCode 229 判斷）
    if (e.key === 'Enter' && !e.isComposing && e.keyCode !== 229) sendDanmaku();
  });
  $('danmakuToggle').onclick = () => setDanmakuOn(!danmakuOn);
  setDanmakuOn(danmakuOn);
  $('voiceToggle').onclick = () => {
    if (!voiceOn && !danmakuOn) setDanmakuOn(true); // 彈幕關著就不會唸，一起打開
    setVoiceOn(!voiceOn, true);
  };
  setVoiceOn(voiceOn);
  // 重新整理後語音仍是開的：第一次點擊時用無聲的一則取得發聲許可
  if (voiceOn) document.addEventListener('click', () => { if (voiceOn && !speaking) synth.speak(new SpeechSynthesisUtterance('')); }, { once: true });
  window.addEventListener('pagehide', stopVoice);
  $('modalClose').onclick = closeModal;
  window.addEventListener('beforeunload', (e) => {
    if (!S.leaving && !S.solo && S.role === 'host' && S.game && S.game.phase === 'playing') { e.preventDefault(); e.returnValue = ''; }
  });

  // 預填
  const savedName = sessionStorage.getItem('dune.name');
  if (savedName) $('nameInput').value = savedName;
  const params = new URLSearchParams(location.search);
  const roomParam = (params.get('room') || '').toUpperCase();
  if (resumeHost(roomParam)) {
    // 房主重新整理：已從存檔接回
  } else if (roomParam) {
    $('roomInput').value = roomParam;
    // 重新整理時自動重連（房主自己的房號除外：存檔不在就表示房間已經結束）
    if (savedName && sessionStorage.getItem('dune.hostRoom') !== roomParam) startJoin(roomParam);
    else if (!savedName) $('entryMsg').textContent = '輸入暱稱後按「加入」即可進入房間 ' + roomParam;
  }

  window.__dune = S; // 除錯用
})();
