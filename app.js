/* 沙丘疊駝賽 — 連線（PeerJS）與畫面 */
(function () {
  'use strict';
  const G = window.DuneGame;
  const $ = (id) => document.getElementById(id);
  const esc = (s) => String(s).replace(/[&<>"']/g, (c) => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;', "'": '&#39;' }[c]));
  const PREFIX = 'dune-stack-race-';
  const COLORS = { white: '#f6f3ec', yellow: '#f2c94c', orange: '#ee8a3c', green: '#5fbf85', blue: '#4e95d0' };

  const MAX_RETRIES = 20;          // 訪客斷線後最多自動重連次數
  const RATE_WINDOW = 5000, RATE_MAX = 40; // 每條連線 5 秒內最多處理的訊息數

  const DANMAKU_MAX = 30;          // 彈幕字數上限
  const DANMAKU_COOLDOWN = 1000;   // 自己兩則彈幕的最短間隔（毫秒）
  const DANMAKU_HOST_GAP = 500;    // 房主端的限速，放寬一點以容許網路延遲造成的擠壓
  const DANMAKU_LANE = 36;         // 每條彈幕軌道的高度（px）
  const DANMAKU_ACTIVE = 40;       // 畫面上（含排隊中）最多幾則，超過就丟棄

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
    role: null, peer: null, conn: null, conns: new Map(), tokens: {},
    room: null, myName: '', lobby: [], game: null, view: null,
    tileMode: null, shownLeg: 0, shownFinal: false, animSeq: 0, disconnected: false, retries: 0,
    danmakuAt: {}, // 房主用：每位玩家上次發彈幕的時間
    gameNo: 0, // 第幾局（房主每開一局 +1，訪客用來判斷是否換新局）
  };

  /* ---------- 收到房主資料時的檢查（防止格式錯誤或惡意資料弄壞畫面） ---------- */
  const isCamel = (c) => G.CAMELS.includes(c);
  const toInt = (n, min, max) => { n = Math.floor(Number(n)); if (!isFinite(n)) n = min; return Math.max(min, Math.min(max, n)); };
  const toStr = (s, n) => String(s == null ? '' : s).slice(0, n);
  const arr = (a, max) => (Array.isArray(a) ? a.slice(0, max) : []);

  function sanitizeLobby(l) {
    return arr(l, 8).filter((p) => p && typeof p === 'object').map((p) => ({
      id: toStr(p.id, 24), name: cleanName(p.name) || '玩家', online: !!p.online, host: !!p.host,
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
    u.searchParams.set('room', code);
    history.replaceState(null, '', u.toString());
  }
  function needPeer() {
    if (typeof Peer === 'undefined') {
      $('entryMsg').textContent = '無法載入連線元件（PeerJS），請確認網路連線後重新整理。';
      return false;
    }
    return true;
  }

  /* ================= 房主 ================= */
  function startHost() {
    const name = getName();
    if (!name || !needPeer()) return;
    S.role = 'host';
    S.myName = name;
    S.room = genCode();
    $('entryMsg').textContent = '建立房間中…';
    const peer = new Peer(PREFIX + S.room);
    S.peer = peer;
    peer.on('open', () => {
      S.lobby = [{ id: myId, name, online: true, host: true }];
      setRoomInUrl(S.room);
      sessionStorage.setItem('dune.hostRoom', S.room);
      showRoom();
      broadcast();
    });
    peer.on('connection', (conn) => {
      conn._rate = { start: Date.now(), n: 0 };
      conn.on('data', (msg) => {
        const r = conn._rate, now = Date.now();
        if (now - r.start > RATE_WINDOW) { r.start = now; r.n = 0; }
        if (++r.n > RATE_MAX) return; // 訊息太多，丟棄
        try { hostOnData(conn, msg); } catch (e) { console.warn('bad message', e); }
      });
      conn.on('close', () => hostOnClose(conn));
      conn.on('error', () => hostOnClose(conn));
      // 10 秒內沒有完成加入的連線直接關閉
      setTimeout(() => { if (!S.conns.has(conn)) { try { conn.close(); } catch (e) { /* ignore */ } } }, 10000);
    });
    peer.on('disconnected', () => { try { peer.reconnect(); } catch (e) { /* ignore */ } });
    peer.on('error', (err) => {
      if (err.type === 'unavailable-id') { peer.destroy(); startHost(); return; }
      if (err.type === 'peer-unavailable') return;
      $('entryMsg').textContent = '連線錯誤：' + err.type;
      toast('連線錯誤：' + err.type);
    });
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
      if (!existing && S.lobby.length >= 8) return reject('房間已滿（最多 8 人）');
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
    render();
  }

  /* ================= 訪客 ================= */
  function startJoin(codeArg) {
    const name = getName();
    if (!name || !needPeer()) return;
    const code = (codeArg || $('roomInput').value).trim().toUpperCase();
    if (!/^[A-Z0-9]{6}$/.test(code)) { $('entryMsg').textContent = '請輸入 6 碼房號'; return; }
    S.role = 'guest';
    S.rejected = false;
    S.myName = name;
    S.room = code;
    $('entryMsg').textContent = '連線中…';
    if (S.peer) S.peer.destroy();
    const peer = new Peer();
    S.peer = peer;
    peer.on('open', () => connectToHost());
    peer.on('disconnected', () => { try { peer.reconnect(); } catch (e) { /* ignore */ } });
    peer.on('error', (err) => {
      if (err.type === 'peer-unavailable') {
        if (S.view || S.lobby.length) { S.disconnected = true; render(); scheduleReconnect(); }
        else { $('entryMsg').textContent = '找不到房間 ' + code + '，請確認房號，或房主是否還開著頁面。'; S.role = null; }
        return;
      }
      $('entryMsg').textContent = '連線錯誤：' + err.type;
    });
  }

  function scheduleReconnect() {
    if (S.reconnectTimer || S.rejected) return;
    if (S.retries >= MAX_RETRIES) {
      toast('無法重新連上房主，請確認房主還開著頁面後重新整理');
      return;
    }
    S.retries++;
    S.reconnectTimer = setTimeout(() => {
      S.reconnectTimer = null;
      if (S.disconnected && S.peer && !S.peer.destroyed) connectToHost();
    }, 3000);
  }

  function connectToHost() {
    const conn = S.peer.connect(PREFIX + S.room, { reliable: true });
    S.conn = conn;
    conn.on('open', () => {
      S.disconnected = false;
      S.retries = 0;
      setRoomInUrl(S.room);
      conn.send({ type: 'join', id: myId, name: S.myName, token: sessionStorage.getItem('dune.token.' + S.room) || '' });
    });
    conn.on('data', (msg) => {
      if (S.conn !== conn || !msg || typeof msg !== 'object') return;
      if (msg.type === 'state') {
        S.lobby = sanitizeLobby(msg.lobby);
        S.view = sanitizeView(msg.view);
        const gameNo = toInt(msg.gameNo, 0, 1e9);
        if (!S.view || gameNo !== S.gameNo) {
          // 換新局：清掉上一局的結算紀錄，並關閉還開著的結算視窗
          S.gameNo = gameNo;
          S.shownLeg = 0;
          S.shownFinal = false;
          S.animSeq = 0;
          $('modal').classList.add('hidden');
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
        S.role = null;
        S.rejected = true;
        S.view = null;
        S.lobby = [];
        render();
        showEntry();
      }
    });
    conn.on('close', () => {
      if (S.conn !== conn || S.rejected) return;
      S.disconnected = true;
      render();
      toast('與房主斷線，嘗試重新連線…');
      scheduleReconnect();
    });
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

  function showDanmaku(pid, name, text) {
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
    if (!on) { $('danmakuLayer').textContent = ''; laneFreeAt = []; }
    $('danmakuToggle').textContent = on ? '彈幕：開' : '彈幕：關';
    $('danmakuToggle').setAttribute('aria-pressed', String(on));
  }

  /* ================= 畫面 ================= */
  function showEntry() { $('entry').classList.remove('hidden'); $('room').classList.add('hidden'); }
  function showRoom() {
    $('entry').classList.add('hidden');
    $('room').classList.remove('hidden');
    $('roomCode').textContent = S.room;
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
      let inner = '<span class="num">' + pos + '</span>';
      for (const camel of v.stacks[pos]) inner += camelSVG(camel, movedSet.has(camel) ? 'moved' : '');
      const t = v.tiles[pos];
      if (t) {
        const owner = v.players.find((p) => p.id === t.owner);
        inner += '<div class="tile-marker ' + t.type + '">' + (t.type === 'oasis' ? '<span>綠洲</span><span>+1</span>' : '<span>蜃樓</span><span>−1</span>') +
          '<small>' + esc(owner ? owner.name : '') + '</small></div>';
      }
      html += '<div class="' + cls.join(' ') + '" data-pos="' + pos + '" style="grid-row:' + r + ';grid-column:' + c + '">' + inner + '</div>';
    }
    let fin = '<span class="num">終點</span>';
    for (let p = 17; p < v.stacks.length; p++) for (const camel of v.stacks[p]) fin += camelSVG(camel, movedSet.has(camel) ? 'moved' : '');
    html += '<div class="cell finish" style="grid-row:2;grid-column:1">' + fin + '</div>';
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
    $('statusbar').textContent = '房號 ' + S.room + ' · 第 ' + v.leg + ' 賽段' + (S.disconnected ? ' · ⚠ 連線中斷' : '');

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
      fx.textContent = v.log[v.log.length - 1] || '';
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
      og += '<div>' + label + '</div>' + G.CAMELS.map((c) =>
        '<button class="btn" data-overall="' + kind + '" data-camel="' + c + '"' + (mine && !used.includes(c) ? '' : ' disabled') + '>' +
        (used.includes(c) ? '✓' : '押') + '</button>').join('');
    }
    const myBets = [];
    v.winBets.forEach((b) => { if (b.playerId === myId && b.camel) myBets.push('冠軍：' + G.cname(b.camel)); });
    v.loseBets.forEach((b) => { if (b.playerId === myId && b.camel) myBets.push('墊底：' + G.cname(b.camel)); });
    og += '<div style="grid-column:1/-1;font-weight:400;color:var(--muted)">我的總下注：' + (myBets.length ? myBets.join('、') : '尚無') +
      '　｜　冠軍卡 ' + v.winBets.length + ' 張、墊底卡 ' + v.loseBets.length + ' 張</div>';
    $('overallBets').innerHTML = og;

    // 玩家
    $('players').innerHTML = v.players.map((p, i) => {
      const lp = S.lobby.find((x) => x.id === p.id);
      const online = lp ? lp.online : true;
      const cls = ['player'];
      if (i === v.turn && v.phase === 'playing') cls.push('turn');
      if (!online) cls.push('offline');
      const bets = p.legBets.map((b) => '<span class="chip bg-' + b.camel + '">' + b.value + '</span>').join('');
      return '<div class="' + cls.join(' ') + '"><div class="top"><span>' + esc(p.name) +
        (p.id === myId ? ' <span class="tag">你</span>' : '') + (lp && lp.host ? ' <span class="tag">房主</span>' : '') +
        (!online ? ' <span class="tag">離線</span>' : '') + '</span><span class="money">' + p.money + '</span></div>' +
        '<div class="meta">金字塔票×' + p.tickets + (p.tile ? '　沙漠板@' + p.tile : '') + '　總下注 ' + (p.overallCount || 0) + ' 張' +
        (bets ? '　賽段：' + bets : '') + '</div></div>';
    }).join('');
    const curLobby = S.lobby.find((x) => cur && x.id === cur.id);
    $('skipBtn').classList.toggle('hidden', !(S.role === 'host' && v.phase === 'playing' && curLobby && !curLobby.online));

    // 紀錄
    const log = $('log');
    log.innerHTML = v.log.slice(-80).map((l) => '<li>' + esc(l) + '</li>').join('');
    log.scrollTop = log.scrollHeight;

    // 結算視窗
    if (v.phase === 'ended' && !S.shownFinal) {
      S.shownFinal = true;
      showFinal(v);
    } else if (v.lastLegResult && v.lastLegResult.leg > S.shownLeg && v.phase === 'playing') {
      S.shownLeg = v.lastLegResult.leg;
      showLegResult(v.lastLegResult);
    }
  }

  const fmt = (n) => '<span class="' + (n > 0 ? 'pos' : n < 0 ? 'neg' : '') + '">' + (n > 0 ? '+' : '') + n + '</span>';

  function showLegResult(r) {
    $('modalBody').innerHTML = '<h2>第 ' + r.leg + ' 賽段結算</h2><p>第一名：' + G.cname(r.first) + '　第二名：' + G.cname(r.second) + '</p>' +
      '<table><tr><th>玩家</th><th>下注牌</th><th>變化</th></tr>' +
      r.rows.map((x) => '<tr><td>' + esc(x.name) + '</td><td>' + (esc(x.details.join('、')) || '—') + '</td><td>' + fmt(x.delta) + '</td></tr>').join('') +
      '</table><p class="sub">下注牌、金字塔票與沙漠板已收回，骰子放回金字塔。</p>';
    $('modal').classList.remove('hidden');
  }

  function showFinal(v) {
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
    if (again) again.onclick = () => { $('modal').classList.add('hidden'); hostStart(); };
  }

  function renderLobby() {
    $('lobbyPlayers').innerHTML = S.lobby.map((p) => '<li><span>' + esc(p.name) + (p.id === myId ? '（你）' : '') + '</span><span>' +
      (p.host ? '房主' : '') + '</span></li>').join('');
    const isHost = S.role === 'host';
    $('startBtn').classList.toggle('hidden', !isHost);
    $('startBtn').disabled = S.lobby.length < 2;
    $('roomMsg').textContent = isHost
      ? (S.lobby.length < 2 ? '等待朋友加入…（至少 2 人）' : '人數到齊就可以開始！')
      : (S.disconnected ? '與房主斷線，重新連線中…' : '等待房主開始遊戲…');
    $('statusbar').textContent = S.room ? '房號 ' + S.room + ' · ' + S.lobby.length + ' 人' : '';
  }

  function render() {
    const inRoom = S.lobby.length > 0;
    $('danmakuBar').classList.toggle('hidden', !inRoom);
    document.body.classList.toggle('has-danmaku', inRoom);
    if (S.view) {
      $('lobby').classList.add('hidden');
      $('game').classList.remove('hidden');
      renderGame();
    } else {
      $('game').classList.add('hidden');
      $('lobby').classList.remove('hidden');
      if (S.room) renderLobby();
    }
  }

  /* ================= 事件 ================= */
  $('hostBtn').onclick = startHost;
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
  $('danmakuInput').addEventListener('keydown', (e) => {
    // 注音等輸入法選字時的 Enter 不算送出（Safari 用 keyCode 229 判斷）
    if (e.key === 'Enter' && !e.isComposing && e.keyCode !== 229) sendDanmaku();
  });
  $('danmakuToggle').onclick = () => setDanmakuOn(!danmakuOn);
  setDanmakuOn(danmakuOn);
  $('modalClose').onclick = () => $('modal').classList.add('hidden');
  window.addEventListener('beforeunload', (e) => {
    if (S.role === 'host' && S.game && S.game.phase === 'playing') { e.preventDefault(); e.returnValue = ''; }
  });

  // 預填
  const savedName = sessionStorage.getItem('dune.name');
  if (savedName) $('nameInput').value = savedName;
  const params = new URLSearchParams(location.search);
  const roomParam = (params.get('room') || '').toUpperCase();
  if (roomParam) {
    $('roomInput').value = roomParam;
    // 重新整理時自動重連（房主自己的房號除外：房主重整後原房間就消失了）
    if (savedName && sessionStorage.getItem('dune.hostRoom') !== roomParam) startJoin(roomParam);
    else if (!savedName) $('entryMsg').textContent = '輸入暱稱後按「加入」即可進入房間 ' + roomParam;
  }

  window.__dune = S; // 除錯用
})();
