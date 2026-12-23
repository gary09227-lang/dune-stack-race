/* 沙丘疊駝賽 — 規則引擎（純邏輯，無 DOM / 網路） */
(function (global) {
  'use strict';

  const CAMELS = ['white', 'yellow', 'orange', 'green', 'blue'];
  const CAMEL_NAMES = { white: '白', yellow: '黃', orange: '橙', green: '綠', blue: '藍' };
  const TRACK_LEN = 16;
  const LEG_VALUES = [5, 3, 2];
  const OVERALL_PAYOUT = [8, 5, 3, 2, 1];
  const START_MONEY = 3;

  const clone = (o) => JSON.parse(JSON.stringify(o));
  const rollDie = (rng) => 1 + Math.floor((rng || Math.random)() * 3);
  const cname = (c) => CAMEL_NAMES[c] + '駝';

  /* ---------- 查詢 ---------- */
  function findCamel(state, camel) {
    for (let p = 1; p < state.stacks.length; p++) {
      const i = state.stacks[p].indexOf(camel);
      if (i >= 0) return { pos: p, height: i };
    }
    return null;
  }

  // 由第一名到最後一名
  function ranking(state) {
    const out = [];
    for (let p = state.stacks.length - 1; p >= 1; p--) {
      const s = state.stacks[p];
      for (let i = s.length - 1; i >= 0; i--) out.push(s[i]);
    }
    return out;
  }

  function playerIndex(state, pid) {
    return state.players.findIndex((p) => p.id === pid);
  }

  /* ---------- 建立遊戲 ---------- */
  function createGame(playerList, rng) {
    const stacks = [];
    for (let i = 0; i <= TRACK_LEN + 4; i++) stacks.push([]);
    const order = shuffle(CAMELS.slice(), rng);
    const setup = [];
    for (const c of order) {
      const v = rollDie(rng);
      stacks[v].push(c);
      setup.push(cname(c) + '→第' + v + '格');
    }
    const legStacks = {};
    CAMELS.forEach((c) => (legStacks[c] = LEG_VALUES.slice()));
    const state = {
      players: playerList.map((p) => ({
        id: p.id,
        name: p.name,
        money: START_MONEY,
        tickets: 0,
        legBets: [],
        tile: null,
        overallUsed: [],
      })),
      stacks,
      tiles: {},
      diceLeft: CAMELS.slice(),
      rolled: [],
      legStacks,
      winBets: [],
      loseBets: [],
      turn: 0,
      leg: 1,
      phase: 'playing',
      lastRoll: null,
      lastLegResult: null,
      finalResult: null,
      log: ['遊戲開始！起始擲骰：' + setup.join('、')],
      seq: 0,
    };
    return state;
  }

  function shuffle(a, rng) {
    const r = rng || Math.random;
    for (let i = a.length - 1; i > 0; i--) {
      const j = Math.floor(r() * (i + 1));
      [a[i], a[j]] = [a[j], a[i]];
    }
    return a;
  }

  /* ---------- 移動 ---------- */
  function moveCamel(state, camel, steps) {
    const at = findCamel(state, camel);
    const from = state.stacks[at.pos];
    const unit = from.splice(at.height);
    let pos = at.pos + steps;
    let underneath = false;
    let note = '';
    const tile = pos <= TRACK_LEN ? state.tiles[pos] : null;
    if (tile) {
      const owner = state.players[playerIndex(state, tile.owner)];
      if (owner) owner.money += 1;
      if (tile.type === 'oasis') {
        pos += 1;
        note = '踩到 ' + (owner ? owner.name : '') + ' 的綠洲 +1';
      } else {
        pos -= 1;
        underneath = true;
        note = '踩到 ' + (owner ? owner.name : '') + ' 的蜃樓 −1';
      }
    }
    pos = Math.min(pos, state.stacks.length - 1);
    if (underneath) state.stacks[pos] = unit.concat(state.stacks[pos]);
    else state.stacks[pos] = state.stacks[pos].concat(unit);
    return { from: at.pos, to: pos, carried: unit.length - 1, note };
  }

  /* ---------- 結算 ---------- */
  function scoreLeg(state) {
    const rank = ranking(state);
    const first = rank[0], second = rank[1];
    const rows = state.players.map((p) => {
      let delta = 0;
      const details = [];
      for (const b of p.legBets) {
        const v = b.camel === first ? b.value : b.camel === second ? 1 : -1;
        delta += v;
        details.push(cname(b.camel) + (v > 0 ? '+' : '') + v);
      }
      const before = p.money;
      p.money = Math.max(0, p.money + delta);
      return { id: p.id, name: p.name, delta: p.money - before, details };
    });
    state.lastLegResult = { leg: state.leg, first, second, rows };
    state.log.push('第 ' + state.leg + ' 賽段結束：第一 ' + cname(first) + '、第二 ' + cname(second));
  }

  function resetLeg(state) {
    state.players.forEach((p) => {
      p.legBets = [];
      p.tickets = 0;
      p.tile = null;
    });
    CAMELS.forEach((c) => (state.legStacks[c] = LEG_VALUES.slice()));
    state.tiles = {};
    state.diceLeft = CAMELS.slice();
    state.rolled = [];
    state.leg += 1;
  }

  function scoreOverall(state) {
    const rank = ranking(state);
    const winner = rank[0], loser = rank[rank.length - 1];
    const deltas = {};
    state.players.forEach((p) => (deltas[p.id] = { win: [], lose: [] }));
    const pay = (bets, target, key) => {
      let n = 0;
      for (const b of bets) {
        const p = state.players[playerIndex(state, b.playerId)];
        if (!p) continue;
        let v;
        if (b.camel === target) {
          v = OVERALL_PAYOUT[n] !== undefined ? OVERALL_PAYOUT[n] : 1;
          n++;
        } else v = -1;
        p.money = Math.max(0, p.money + v);
        deltas[p.id][key].push(cname(b.camel) + (v > 0 ? '+' : '') + v);
      }
    };
    pay(state.winBets, winner, 'win');
    pay(state.loseBets, loser, 'lose');
    const standings = state.players
      .map((p) => ({ id: p.id, name: p.name, money: p.money, win: deltas[p.id].win, lose: deltas[p.id].lose }))
      .sort((a, b) => b.money - a.money);
    state.finalResult = { winner, loser, standings };
    state.log.push('比賽結束！總冠軍 ' + cname(winner) + '、總墊底 ' + cname(loser) + '。贏家：' + winnerNames(standings));
  }

  // 金額最高的玩家；同分時並列
  function winnerNames(standings) {
    return standings.filter((s) => s.money === standings[0].money).map((s) => s.name).join('、');
  }

  function nextTurn(state) {
    state.turn = (state.turn + 1) % state.players.length;
  }

  /* ---------- 行動 ---------- */
  function validTilePositions(state, pid) {
    const out = [];
    for (let pos = 2; pos <= TRACK_LEN; pos++) {
      if (canPlaceTile(state, pid, pos)) out.push(pos);
    }
    return out;
  }

  function canPlaceTile(state, pid, pos) {
    if (pos < 2 || pos > TRACK_LEN) return false;
    if (state.stacks[pos].length) return false;
    for (const q of [pos - 1, pos, pos + 1]) {
      const t = state.tiles[q];
      if (t && t.owner !== pid) return false;
    }
    return true;
  }

  // 回傳 { ok, state, error }
  function applyAction(prev, pid, action, rng) {
    if (prev.phase !== 'playing') return { ok: false, error: '遊戲已結束' };
    const idx = playerIndex(prev, pid);
    if (idx < 0) return { ok: false, error: '你不是玩家' };
    if (action.type !== 'skip' && idx !== prev.turn) return { ok: false, error: '還沒輪到你' };
    const state = clone(prev);
    const me = state.players[idx];
    state.lastRoll = null;
    state.lastLegResult = null;

    switch (action.type) {
      case 'legBet': {
        if (!CAMELS.includes(action.camel)) return { ok: false, error: '無效的駱駝' };
        const st = state.legStacks[action.camel];
        if (!st.length) return { ok: false, error: '這隻駱駝的下注牌已拿完' };
        const value = st.shift();
        me.legBets.push({ camel: action.camel, value });
        state.log.push(me.name + ' 拿了 ' + cname(action.camel) + ' 賽段下注牌（' + value + '）');
        break;
      }
      case 'tile': {
        const pos = action.pos | 0;
        const type = action.tileType === 'mirage' ? 'mirage' : 'oasis';
        if (!canPlaceTile(state, pid, pos)) return { ok: false, error: '這格不能放沙漠板' };
        if (me.tile !== null && me.tile === pos && state.tiles[pos].type === type)
          return { ok: false, error: '沙漠板已經在這裡了' };
        if (me.tile !== null) delete state.tiles[me.tile];
        state.tiles[pos] = { owner: pid, type };
        me.tile = pos;
        state.log.push(me.name + ' 在第 ' + pos + ' 格放了' + (type === 'oasis' ? '綠洲（+1）' : '蜃樓（−1）'));
        break;
      }
      case 'roll': {
        if (!state.diceLeft.length) return { ok: false, error: '金字塔沒有骰子了' };
        const r = rng || Math.random;
        const ci = Math.floor(r() * state.diceLeft.length);
        const camel = state.diceLeft.splice(ci, 1)[0];
        const value = rollDie(rng);
        me.money += 1;
        me.tickets += 1;
        state.rolled.push({ camel, value });
        const mv = moveCamel(state, camel, value);
        state.lastRoll = { camel, value, by: pid, from: mv.from, to: mv.to, seq: ++state.seq };
        state.log.push(
          me.name + ' 擲出 ' + cname(camel) + ' ' + value + ' 點：第' + mv.from + '→第' + mv.to + '格' +
            (mv.carried ? '（背著 ' + mv.carried + ' 隻）' : '') + (mv.note ? '，' + mv.note : '')
        );
        if (mv.to > TRACK_LEN) {
          scoreLeg(state);
          scoreOverall(state);
          state.phase = 'ended';
          return { ok: true, state };
        }
        if (!state.diceLeft.length) {
          scoreLeg(state);
          resetLeg(state);
        }
        break;
      }
      case 'overall': {
        const kind = action.kind === 'lose' ? 'lose' : 'win';
        if (!CAMELS.includes(action.camel)) return { ok: false, error: '無效的駱駝' };
        if (me.overallUsed.includes(action.camel)) return { ok: false, error: '這個顏色的總下注卡已用過' };
        me.overallUsed.push(action.camel);
        (kind === 'win' ? state.winBets : state.loseBets).push({ playerId: pid, camel: action.camel });
        state.log.push(me.name + ' 秘密押了一張總' + (kind === 'win' ? '冠軍' : '墊底') + '卡');
        break;
      }
      case 'skip': {
        const cur = state.players[state.turn];
        state.log.push('跳過 ' + cur.name + ' 的回合');
        break;
      }
      default:
        return { ok: false, error: '未知的行動' };
    }
    nextTurn(state);
    trimLog(state);
    return { ok: true, state };
  }

  // 紀錄只保留最近 200 筆，避免長局訊息越來越大
  function trimLog(state) {
    if (state.log.length > 200) state.log.splice(0, state.log.length - 200);
  }

  // 傳給某位玩家看的版本：隱藏別人的總下注內容與用過的顏色
  function viewFor(state, pid) {
    const v = clone(state);
    if (state.phase === 'ended') return v;
    const hide = (b) => (b.playerId === pid ? b : { playerId: b.playerId, camel: null });
    v.winBets = v.winBets.map(hide);
    v.loseBets = v.loseBets.map(hide);
    v.players.forEach((p) => {
      if (p.id !== pid) {
        p.overallCount = p.overallUsed.length;
        p.overallUsed = [];
      } else p.overallCount = p.overallUsed.length;
    });
    return v;
  }

  /* ---------- 電腦玩家：完全隨機 ---------- */
  // 先從目前做得到的行動種類裡隨機挑一種，再隨機決定內容
  function randomAction(state, pid, rng) {
    const r = rng || Math.random;
    const pick = (a) => a[Math.floor(r() * a.length)];
    const me = state.players[playerIndex(state, pid)];
    const groups = [[{ type: 'roll' }]];
    groups.push(CAMELS.filter((c) => state.legStacks[c].length).map((camel) => ({ type: 'legBet', camel })));
    const tiles = [];
    for (const pos of validTilePositions(state, pid)) {
      for (const tileType of ['oasis', 'mirage']) {
        if (me.tile === pos && state.tiles[pos].type === tileType) continue; // 原地放同一種不算行動
        tiles.push({ type: 'tile', pos, tileType });
      }
    }
    groups.push(tiles);
    const overall = [];
    for (const camel of CAMELS) {
      if (!me.overallUsed.includes(camel)) overall.push({ type: 'overall', kind: 'win', camel }, { type: 'overall', kind: 'lose', camel });
    }
    groups.push(overall);
    return pick(pick(groups.filter((g) => g.length)));
  }

  /* ---------- 自測 ---------- */
  function selfTest() {
    const results = [];
    const check = (name, cond) => results.push((cond ? '✔ ' : '✘ ') + name);
    const mk = () => {
      const s = createGame([{ id: 'a', name: 'A' }, { id: 'b', name: 'B' }]);
      s.stacks = s.stacks.map(() => []);
      return s;
    };

    // 疊放移動：帶著上面的駱駝
    let s = mk();
    s.stacks[3] = ['white', 'yellow', 'orange'];
    s.stacks[5] = ['green'];
    moveCamel(s, 'yellow', 2);
    check('疊放：只帶上方駱駝', s.stacks[3].join() === 'white' && s.stacks[5].join() === 'green,yellow,orange');

    // 綠洲：前進並疊到最上，板主 +1
    s = mk();
    s.stacks[2] = ['blue'];
    s.stacks[5] = ['white'];
    s.tiles[4] = { owner: 'b', type: 'oasis' };
    moveCamel(s, 'blue', 2);
    check('綠洲 +1 疊最上', s.stacks[5].join() === 'white,blue');
    check('綠洲板主得 1 元', s.players[1].money === 4);

    // 蜃樓：後退並鑽到最下
    s = mk();
    s.stacks[2] = ['blue'];
    s.stacks[3] = ['white'];
    s.tiles[4] = { owner: 'a', type: 'mirage' };
    moveCamel(s, 'blue', 2);
    check('蜃樓 −1 鑽最下', s.stacks[3].join() === 'blue,white');

    // 排名
    s = mk();
    s.stacks[3] = ['white', 'yellow'];
    s.stacks[6] = ['orange'];
    s.stacks[1] = ['green', 'blue'];
    check('排名', ranking(s).join() === 'orange,yellow,white,blue,green');

    // 沙漠板規則
    s = mk();
    s.stacks[3] = ['white'];
    s.tiles[6] = { owner: 'b', type: 'oasis' };
    check('沙漠板不可放第1格', !canPlaceTile(s, 'a', 1));
    check('沙漠板不可放有駱駝的格子', !canPlaceTile(s, 'a', 3));
    check('沙漠板不可與他人相鄰', !canPlaceTile(s, 'a', 5) && !canPlaceTile(s, 'a', 7));
    check('沙漠板可放空格', canPlaceTile(s, 'a', 9));

    // 賽段結算
    s = mk();
    s.stacks[8] = ['white'];
    s.stacks[7] = ['yellow'];
    s.stacks[2] = ['orange', 'green', 'blue'];
    s.players[0].legBets = [{ camel: 'white', value: 5 }, { camel: 'yellow', value: 3 }];
    s.players[1].legBets = [{ camel: 'blue', value: 5 }, { camel: 'green', value: 5 }, { camel: 'orange', value: 5 }, { camel: 'green', value: 3 }];
    scoreLeg(s);
    check('賽段結算：第一名牌面+第二名1', s.players[0].money === 3 + 5 + 1);
    check('賽段結算：錯 −1 且不低於 0', s.players[1].money === 0);

    // 總結算
    s = mk();
    s.stacks[17] = ['white'];
    s.stacks[2] = ['blue', 'yellow', 'orange', 'green'];
    s.winBets = [{ playerId: 'b', camel: 'white' }, { playerId: 'a', camel: 'white' }];
    s.loseBets = [{ playerId: 'a', camel: 'green' }, { playerId: 'b', camel: 'blue' }];
    scoreOverall(s);
    // 冠軍 white：b 先押 +8、a 後押 +5；墊底是最下面的 blue：a 押 green −1、b 押 blue +8
    check('總冠軍/墊底依序 8/5，猜錯 −1', s.players[1].money === 3 + 8 + 8 && s.players[0].money === 3 + 5 - 1);

    // 同分並列
    check('同分時並列贏家', winnerNames([{ name: 'A', money: 9 }, { name: 'B', money: 9 }, { name: 'C', money: 4 }]) === 'A、B');
    check('沒有同分時只有一位贏家', winnerNames([{ name: 'A', money: 9 }, { name: 'B', money: 8 }]) === 'A');

    // 完整模擬數局不出錯
    let okRuns = 0;
    for (let g = 0; g < 200; g++) {
      let st = createGame([{ id: 'a', name: 'A' }, { id: 'b', name: 'B' }, { id: 'c', name: 'C' }]);
      let guard = 0;
      while (st.phase === 'playing' && guard++ < 1000) {
        const pid = st.players[st.turn].id;
        const r = Math.random();
        let act;
        if (r < 0.15) act = { type: 'legBet', camel: CAMELS[Math.floor(Math.random() * 5)] };
        else if (r < 0.25) {
          const v = validTilePositions(st, pid);
          act = v.length ? { type: 'tile', pos: v[Math.floor(Math.random() * v.length)], tileType: Math.random() < 0.5 ? 'oasis' : 'mirage' } : { type: 'roll' };
        } else if (r < 0.3) act = { type: 'overall', kind: Math.random() < 0.5 ? 'win' : 'lose', camel: CAMELS[Math.floor(Math.random() * 5)] };
        else act = { type: 'roll' };
        const res = applyAction(st, pid, act);
        if (res.ok) st = res.state;
        else st = applyAction(st, pid, { type: 'roll' }).state;
        const total = st.stacks.reduce((n, x) => n + x.length, 0);
        if (total !== 5) throw new Error('駱駝數量錯誤');
      }
      if (st.phase === 'ended' && st.finalResult) okRuns++;
    }
    check('隨機模擬 200 局皆正常結束', okRuns === 200);

    // 電腦玩家：每一步都必須合法，且每局都能結束
    let botRuns = 0, botIllegal = 0;
    for (let g = 0; g < 200; g++) {
      let st = createGame(['a', 'b', 'c', 'd'].map((id) => ({ id, name: id })));
      let guard = 0;
      while (st.phase === 'playing' && guard++ < 5000) {
        const pid = st.players[st.turn].id;
        const res = applyAction(st, pid, randomAction(st, pid));
        if (!res.ok) { botIllegal++; break; }
        st = res.state;
      }
      if (st.phase === 'ended') botRuns++;
    }
    check('電腦玩家 200 局皆合法且正常結束', botRuns === 200 && botIllegal === 0);

    const pass = results.every((r) => r.startsWith('✔'));
    return { pass, results };
  }

  global.DuneGame = {
    CAMELS, CAMEL_NAMES, TRACK_LEN, cname,
    createGame, applyAction, viewFor, ranking, findCamel, validTilePositions, canPlaceTile, winnerNames, randomAction, selfTest,
  };
})(typeof window !== 'undefined' ? window : globalThis);
