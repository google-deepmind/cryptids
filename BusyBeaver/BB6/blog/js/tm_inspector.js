// Copyright (c) 2026 Google LLC. All rights reserved.
// Released under Apache 2.0 license as described in the file LICENSE.

/**
 * Client-side 6-state, 2-symbol Turing Machine Simulator & Spacetime Visualizer.
 * Powers the slide-over Machine Inspector Drawer opened when clicking any inline
 * machine chip or representative machine chip in Figure 2.
 */

const STATE_NAMES = ['A', 'B', 'C', 'D', 'E', 'F'];

const DEF_PRETTY = {
  segmented: 'HasSegmentedReduction',
  stack: 'HasStackReduction',
  fixed_arity: 'HasFixedArityReduction',
  word_run: 'HasWordRunReduction',
  one_sided_word_stack: 'HasOneSidedWordStackReduction',
  odometer: 'HasOdometerReduction',
  transducer: 'HasTransducerReduction',
  open_ended: 'Unclassified',
};

function parseTM(tmStr) {
  const parts = String(tmStr || '').trim().split('_');
  const table = [];
  for (let s = 0; s < parts.length; s++) {
    const chunk = parts[s];
    const row = [];
    for (let sym = 0; sym < 2; sym++) {
      const tok = chunk.slice(sym * 3, sym * 3 + 3);
      if (!tok || tok === '---' || tok === 'HHH' || tok.includes('-')) {
        row.push({halt: true, write: 1, dir: 1, next: -1, raw: '---'});
      } else {
        const write = tok[0] === '1' ? 1 : 0;
        const dir = tok[1] === 'L' ? -1 : 1;
        const nextIdx = STATE_NAMES.indexOf(tok[2]);
        row.push({
          halt: nextIdx < 0,
          write,
          dir,
          next: nextIdx,
          raw: tok,
        });
      }
    }
    table.push(row);
  }
  return table;
}

class TMSimulator {
  constructor(tmStr) {
    this.tmStr = tmStr;
    this.table = parseTM(tmStr);
    this.reset();
  }

  reset() {
    this.tape = new Map();
    this.head = 0;
    this.state = 0;
    this.steps = 0;
    this.halted = false;
    this.minPos = 0;
    this.maxPos = 0;
    this.ones = 0;
  }

  step() {
    if (this.halted || !this.table[this.state]) return false;
    const read = this.tape.get(this.head) || 0;
    const tr = this.table[this.state][read];
    if (!tr || tr.halt) {
      this.halted = true;
      this.steps += 1;
      return false;
    }
    if (tr.write !== read) {
      if (tr.write === 1) {
        this.tape.set(this.head, 1);
        this.ones += 1;
      } else {
        this.tape.delete(this.head);
        this.ones -= 1;
      }
    }
    this.head += tr.dir;
    if (this.head < this.minPos) this.minPos = this.head;
    if (this.head > this.maxPos) this.maxPos = this.head;
    this.state = tr.next;
    this.steps += 1;
    return true;
  }

  stepMany(n) {
    let ran = 0;
    for (let i = 0; i < n; i++) {
      if (!this.step()) break;
      ran++;
    }
    return ran;
  }
}

function normalizeTmKey(tmStr) {
  return String(tmStr || '').trim().toUpperCase().replace(/HHH/g, '---');
}

/**
 * Interactive slide-over Machine Inspector Drawer.
 * @param {!Array<!Object>} itemList Array of holdout records.
 * @return {{open: function(*): void, close: function(): void}} Drawer controls.
 */
export function createMachineInspector(itemList) {
  const items = Array.isArray(itemList) ? itemList : [];
  const itemByTm = new Map();
  const e1OrbitSize = new Map();
  for (const it of items) {
    if (!it || !it.tm) continue;
    itemByTm.set(normalizeTmKey(it.tm), it);
    const e1Key = it.e1 || it.tm;
    e1OrbitSize.set(e1Key, (e1OrbitSize.get(e1Key) || 0) + 1);
  }

  const backdrop = document.getElementById('drawerBackdrop');
  const drawer = document.getElementById('tmDrawer');
  const closeBtn = document.getElementById('drawerCloseBtn');
  const titleEl = document.getElementById('drawerTitle');
  const tmStrEl = document.getElementById('drawerTmStr');
  const badgesEl = document.getElementById('drawerBadges');
  const tableWrap = document.getElementById('drawerTableWrap');
  const linksWrap = document.getElementById('drawerLinks');
  const canvas = document.getElementById('drawerSimCanvas');
  const stepReadout = document.getElementById('simStepsVal');
  const stateReadout = document.getElementById('simStateVal');
  const onesReadout = document.getElementById('simOnesVal');
  const btnPlay = document.getElementById('simPlayBtn');
  const btnStep = document.getElementById('simStepBtn');
  const btnReset = document.getElementById('simResetBtn');
  const speedSelect = document.getElementById('simSpeedSelect');

  if (!drawer || !canvas) return {open: () => {}, close: () => {}};

  const ctx = canvas.getContext('2d');
  const STATE_COLORS = ['#60a5fa', '#2dd4bf', '#fbbf24', '#a78bfa', '#34d399', '#fb7185'];

  let sim = null;
  let playing = false;
  let rafId = null;
  let historyRows = [];

  const MAX_ROWS = 180;
  const COLS = 240;
  canvas.width = COLS;
  canvas.height = MAX_ROWS;

  function fmtPow10(v) {
    if (v === null || v === undefined || Number.isNaN(v)) return 'Flat / unmeasured';
    if (v >= 100) return `10^${Math.round(v).toLocaleString()}×`;
    return `10^${Number(v).toFixed(1)}×`;
  }

  function recordSnapshot() {
    if (!sim) return;
    const span = Math.max(40, sim.maxPos - sim.minPos + 12);
    const center = Math.floor((sim.minPos + sim.maxPos) / 2);
    const left = center - Math.floor(span / 2);
    const row = new Uint8Array(COLS);
    for (let x = 0; x < COLS; x++) {
      const tapePos = left + Math.floor((x / COLS) * span);
      row[x] = sim.tape.get(tapePos) || 0;
    }
    const headX = Math.max(0, Math.min(COLS - 1, Math.floor(((sim.head - left) / span) * COLS)));
    historyRows.push({row, headX, state: sim.state});
    if (historyRows.length > MAX_ROWS) historyRows.shift();
  }

  function renderCanvas() {
    ctx.fillStyle = '#0b0f17';
    ctx.fillRect(0, 0, COLS, MAX_ROWS);
    for (let y = 0; y < historyRows.length; y++) {
      const h = historyRows[y];
      ctx.fillStyle = '#cbd5e1';
      for (let x = 0; x < COLS; x++) {
        if (h.row[x]) ctx.fillRect(x, y, 1, 1);
      }
      ctx.fillStyle = STATE_COLORS[h.state % STATE_COLORS.length];
      ctx.fillRect(Math.max(0, h.headX - 1), y, 3, 1);
    }
  }

  function renderTable() {
    if (!sim || !tableWrap) return;
    const table = document.createElement('table');
    table.className = 'tm-table';
    table.innerHTML = `
      <thead>
        <tr>
          <th>State</th>
          <th>Read 0</th>
          <th>Read 1</th>
        </tr>
      </thead>
      <tbody></tbody>
    `;
    const tbody = table.querySelector('tbody');
    const curRead = sim.tape.get(sim.head) || 0;
    for (let s = 0; s < sim.table.length; s++) {
      const tr = document.createElement('tr');
      const tdS = document.createElement('td');
      tdS.className = 'tm-state-col';
      tdS.textContent = STATE_NAMES[s] || String(s);
      tr.appendChild(tdS);
      for (let sym = 0; sym < 2; sym++) {
        const cell = sim.table[s][sym];
        const td = document.createElement('td');
        td.textContent = cell.halt ? 'HALT' : cell.raw;
        if (cell.halt) td.classList.add('tm-halt-cell');
        if (!sim.halted && s === sim.state && sym === curRead) {
          td.classList.add('tm-active-cell');
        }
        tr.appendChild(td);
      }
      tbody.appendChild(tr);
    }
    tableWrap.replaceChildren(table);
  }

  function updateReadouts() {
    if (!sim) return;
    if (stepReadout) stepReadout.textContent = sim.steps.toLocaleString();
    if (stateReadout) stateReadout.textContent = sim.halted ? 'HALT' : (STATE_NAMES[sim.state] || '?');
    if (onesReadout) onesReadout.textContent = sim.ones.toLocaleString();
  }

  function stepFrame() {
    if (!playing || !sim) return;
    const stepsPerRow = Number(speedSelect ? speedSelect.value : 20);
    for (let r = 0; r < 2; r++) {
      sim.stepMany(stepsPerRow);
      recordSnapshot();
      if (sim.halted) {
        playing = false;
        if (btnPlay) btnPlay.textContent = 'Play';
        break;
      }
    }
    renderCanvas();
    updateReadouts();
    renderTable();
    if (playing) {
      rafId = requestAnimationFrame(stepFrame);
    }
  }

  function stopAnim() {
    playing = false;
    if (btnPlay) btnPlay.textContent = 'Play';
    if (rafId) {
      cancelAnimationFrame(rafId);
      rafId = null;
    }
  }

  function resetSim() {
    if (!sim) return;
    sim.reset();
    historyRows = [];
    const stepsPerRow = Number(speedSelect ? speedSelect.value : 20);
    for (let i = 0; i < 90; i++) {
      sim.stepMany(stepsPerRow);
      recordSnapshot();
      if (sim.halted) break;
    }
    renderCanvas();
    updateReadouts();
    renderTable();
  }

  function close() {
    stopAnim();
    drawer.classList.remove('open');
    if (backdrop) backdrop.classList.remove('open');
  }

  function open(keyOrItem) {
    let item = null;
    if (keyOrItem && typeof keyOrItem === 'object') {
      item = keyOrItem;
    } else if (typeof keyOrItem === 'string' && keyOrItem.includes('_')) {
      const norm = normalizeTmKey(keyOrItem);
      item = itemByTm.get(norm) || {tm: norm};
    }
    if (!item || !item.tm) return;
    stopAnim();

    const label = item.name ? item.name : '6-State BB(6) Machine';
    if (titleEl) titleEl.textContent = label;
    if (tmStrEl) tmStrEl.textContent = item.tm;

    if (badgesEl) {
      const defPretty = DEF_PRETTY[item.defKey] || item.defKey;
      const pills = [];
      if (defPretty) pills.push({cls: 'ep-tag ep-tag-lean', text: defPretty});
      if (item.log10Cum !== undefined) {
        pills.push({cls: 'ep-tag ep-tag-bench', text: `Speedup: ${fmtPow10(item.log10Cum)}`});
      }
      if (item.size !== undefined) {
        pills.push({
          cls: 'meta-pill',
          text: `Raw weight: ${item.size} TM${item.size === 1 ? '' : 's'}`,
        });
      }
      const orbitCnt = e1OrbitSize.get(item.e1 || item.tm);
      if (orbitCnt) {
        pills.push({
          cls: 'meta-pill',
          text: `E1 orbit: ${orbitCnt} class${orbitCnt === 1 ? '' : 'es'}`,
        });
      }
      if (item.family) pills.push({cls: 'meta-pill', text: item.family});

      badgesEl.replaceChildren();
      for (const p of pills) {
        const span = document.createElement('span');
        span.className = p.cls;
        span.textContent = p.text;
        badgesEl.appendChild(span);
      }
    }

    if (linksWrap) {
      linksWrap.replaceChildren();
      const bbcLink = document.createElement('a');
      bbcLink.className = 'btn-ghost';
      bbcLink.href = `https://bbchallenge.org/${encodeURIComponent(item.tm)}`;
      bbcLink.target = '_blank';
      bbcLink.rel = 'noopener noreferrer';
      bbcLink.textContent = 'Open in bbchallenge.org ↗';
      linksWrap.appendChild(bbcLink);

      const wikiLink = document.createElement('a');
      wikiLink.className = 'btn-ghost';
      wikiLink.href = item.wikiUrl || `https://wiki.bbchallenge.org/wiki/${encodeURIComponent(item.tm)}`;
      wikiLink.target = '_blank';
      wikiLink.rel = 'noopener noreferrer';
      wikiLink.textContent = item.wiki ? 'BBChallenge Wiki Page ↗' : 'Search BBChallenge Wiki ↗';
      linksWrap.appendChild(wikiLink);

      const copyBtn = document.createElement('button');
      copyBtn.type = 'button';
      copyBtn.className = 'btn-ghost';
      copyBtn.textContent = 'Copy TM string';
      copyBtn.addEventListener('click', () => {
        if (navigator.clipboard) {
          navigator.clipboard.writeText(item.tm).then(() => {
            copyBtn.textContent = 'Copied!';
            setTimeout(() => {
              copyBtn.textContent = 'Copy TM string';
            }, 1400);
          });
        }
      });
      linksWrap.appendChild(copyBtn);
    }

    sim = new TMSimulator(item.tm);
    resetSim();

    drawer.classList.add('open');
    if (backdrop) backdrop.classList.add('open');
  }

  if (btnPlay) {
    btnPlay.addEventListener('click', () => {
      if (!sim) return;
      if (sim.halted) resetSim();
      playing = !playing;
      btnPlay.textContent = playing ? 'Pause' : 'Play';
      if (playing) stepFrame();
    });
  }
  if (btnStep) {
    btnStep.addEventListener('click', () => {
      if (!sim) return;
      stopAnim();
      const stepsPerRow = Number(speedSelect ? speedSelect.value : 20);
      sim.stepMany(stepsPerRow);
      recordSnapshot();
      renderCanvas();
      updateReadouts();
      renderTable();
    });
  }
  if (btnReset) {
    btnReset.addEventListener('click', () => {
      stopAnim();
      resetSim();
    });
  }
  if (closeBtn) closeBtn.addEventListener('click', close);
  if (backdrop) backdrop.addEventListener('click', close);
  window.addEventListener('keydown', (e) => {
    if (e.key === 'Escape' && drawer.classList.contains('open')) close();
  });

  return {open, close};
}
