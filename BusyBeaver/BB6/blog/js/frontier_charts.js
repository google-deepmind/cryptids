// Copyright (c) 2026 Google LLC. All rights reserved.
// Released under Apache 2.0 license as described in the file LICENSE.

/**
 * Interactive Figure 2: Active Open BB(6) Frontier by Formal Behavioral Class.
 * Renders a two-ring SVG sunburst with hover lift, click-to-pin, unit switching
 * (Classes / Raw TMs / E1 orbits), and clickable representative machine chips
 * that launch the live 6-state Turing machine simulator drawer.
 */

function svgEl(tag, attrs = {}) {
  const el = document.createElementNS('http://www.w3.org/2000/svg', tag);
  for (const [k, v] of Object.entries(attrs)) {
    el.setAttribute(k, String(v));
  }
  return el;
}

function arcPath(cx, cy, rIn, rOut, a0, a1) {
  const span = a1 - a0;
  if (span >= Math.PI * 1.999) {
    return [
      'M', (cx + rOut).toFixed(2), cy.toFixed(2),
      'A', rOut, rOut, 0, 1, 1, (cx - rOut).toFixed(2), cy.toFixed(2),
      'A', rOut, rOut, 0, 1, 1, (cx + rOut).toFixed(2), cy.toFixed(2),
      'M', (cx + rIn).toFixed(2), cy.toFixed(2),
      'A', rIn, rIn, 0, 1, 0, (cx - rIn).toFixed(2), cy.toFixed(2),
      'A', rIn, rIn, 0, 1, 0, (cx + rIn).toFixed(2), cy.toFixed(2),
      'Z',
    ].join(' ');
  }
  const gap = span > 0.03 ? 0.01 : 0;
  const s = a0 + gap;
  const e = a1 - gap;
  const x0 = cx + rOut * Math.cos(s);
  const y0 = cy + rOut * Math.sin(s);
  const x1 = cx + rOut * Math.cos(e);
  const y1 = cy + rOut * Math.sin(e);
  const x2 = cx + rIn * Math.cos(e);
  const y2 = cy + rIn * Math.sin(e);
  const x3 = cx + rIn * Math.cos(s);
  const y3 = cy + rIn * Math.sin(s);
  const largeArc = e - s > Math.PI ? 1 : 0;
  return `M ${x0.toFixed(2)} ${y0.toFixed(2)} A ${rOut} ${rOut} 0 ${largeArc} 1 ${x1.toFixed(2)} ${y1.toFixed(2)} L ${x2.toFixed(2)} ${y2.toFixed(2)} A ${rIn} ${rIn} 0 ${largeArc} 0 ${x3.toFixed(2)} ${y3.toFixed(2)} Z`;
}

function median(vals) {
  if (!vals || vals.length === 0) return null;
  const sorted = vals.slice().sort((a, b) => a - b);
  const mid = Math.floor(sorted.length / 2);
  return sorted.length % 2 === 1 ? sorted[mid] : (sorted[mid - 1] + sorted[mid]) / 2;
}

function fmtPow10(log10Val) {
  if (log10Val === null || log10Val === undefined || Number.isNaN(log10Val)) return 'n/a';
  if (log10Val >= 100) return `10^${Math.round(log10Val).toLocaleString()}×`;
  return `10^${Number(log10Val).toFixed(1)}×`;
}

function pickExemplars(sub, limit = 4) {
  return sub
      .slice()
      .sort((a, b) => {
        const aNamed = a.name ? 2 : (a.wiki ? 1 : 0);
        const bNamed = b.name ? 2 : (b.wiki ? 1 : 0);
        if (bNamed !== aNamed) return bNamed - aNamed;
        return (b.log10Cum ?? -1) - (a.log10Cum ?? -1);
      })
      .slice(0, limit);
}

function makeChipsRow(machines, onInspect, label = 'Inspect live TM:') {
  if (!machines || machines.length === 0) return null;
  const row = document.createElement('div');
  row.className = 'machine-chips-row';
  const lbl = document.createElement('span');
  lbl.className = 'machine-chips-lbl';
  lbl.textContent = label;
  row.appendChild(lbl);

  for (const m of machines) {
    const btn = document.createElement('button');
    btn.type = 'button';
    btn.className = 'tm-chip';
    btn.title = m.name ?
        `Open live 6-state TM simulator for ${m.name} (${m.tm})` :
        `Open live 6-state TM simulator for ${m.tm}`;
    if (m.name) {
      const nm = document.createElement('span');
      nm.className = 'tm-chip-name';
      nm.textContent = m.name;
      btn.appendChild(nm);
    }
    const idSp = document.createElement('span');
    idSp.className = 'tm-chip-id';
    idSp.textContent = m.tm;
    btn.appendChild(idSp);
    if (m.log10Cum !== null && m.log10Cum !== undefined) {
      const sp = document.createElement('span');
      sp.className = 'tm-chip-badge';
      sp.textContent = fmtPow10(m.log10Cum);
      btn.appendChild(sp);
    }
    btn.addEventListener('click', (e) => {
      e.stopPropagation();
      onInspect(m);
    });
    row.appendChild(btn);
  }
  return row;
}

function buildFrontierModel(data) {
  const items = Array.isArray(data.items) ? data.items : [];

  const anchorMembers = new Map();
  for (const h of items) {
    const anc = h.e1 || h.tm;
    if (!anchorMembers.has(anc)) anchorMembers.set(anc, []);
    anchorMembers.get(anc).push(h);
  }

  const primaryE1ByDef = new Map();
  anchorMembers.forEach((members, ancTm) => {
    const rep = members.find((m) => m.tm === ancTm) || members[0];
    const domDef = rep.defKey || 'open_ended';
    primaryE1ByDef.set(domDef, (primaryE1ByDef.get(domDef) || 0) + 1);
  });

  return {
    items,
    totalCls: items.length,
    totalRaw: items.reduce((a, x) => a + (x.size || 1), 0),
    totalE1: anchorMembers.size,
    primaryE1ByDef,
  };
}

const DEF_SPECS = [
  {
    key: 'segmented',
    label: 'HasSegmentedReduction',
    short: 'Segmented',
    group: 'formal',
    color: '#0d9488',
    desc: 'Partitioned ≤3-region segmented half-tape schemas combining registers, word runs, and bounded gadgets.',
  },
  {
    key: 'stack',
    label: 'HasStackReduction',
    short: 'Stack',
    group: 'formal',
    color: '#4f46e5',
    desc: 'Two-sided unbounded digit-stack systems with bounded separator views.',
  },
  {
    key: 'fixed_arity',
    label: 'HasFixedArityReduction',
    short: 'Fixed-Arity',
    group: 'formal',
    color: '#d97706',
    desc: 'Fixed-arity counter reductions (e.g., Antihydra, Space Needle, Lucy’s Moonlight).',
  },
  {
    key: 'word_run',
    label: 'HasWordRunReduction',
    short: 'Word-Run',
    group: 'formal',
    color: '#0284c7',
    desc: 'Bilateral word-run stacks with accumulator registers over nowhere-dense block families.',
  },
  {
    key: 'one_sided_word_stack',
    label: 'HasOneSidedWordStackReduction',
    short: 'One-Sided Word-Stack',
    group: 'formal',
    color: '#0891b2',
    desc: 'One-sided word-stack reductions with a bounded DFA guard on the structured half-tape.',
  },
  {
    key: 'odometer',
    label: 'HasOdometerReduction',
    short: 'Odometer',
    group: 'formal',
    color: '#7c3aed',
    desc: 'Mixed-radix odometer stacks and positional bit-streams (e.g., BMO11 Odometer).',
  },
  {
    key: 'transducer',
    label: 'HasTransducerReduction',
    short: 'Transducer',
    group: 'formal',
    color: '#059669',
    desc: 'Bidirectional finite-mode word-stack transducers over sub-Kraft block alphabets.',
  },
  {
    key: 'open_ended',
    label: 'Unclassified',
    short: 'Unclassified',
    group: 'open',
    color: '#e11d48',
    desc: 'Open holdouts outside the seven class-level Lean 4 behavioral reductions.',
  },
];

export function initFrontierCharts(data, onInspectMachine) {
  const model = buildFrontierModel(data);
  let defUnit = 'cls'; // 'cls' | 'raw' | 'e1'
  let defHover = null;
  let defPinned = null;

  function renderDefDiagram() {
    const svgWrap = document.getElementById('figDefSvg');
    const legWrap = document.getElementById('figDefLegend');
    const subEl = document.getElementById('figDefSub');
    const detEl = document.getElementById('figDefDetail');
    if (!svgWrap || !legWrap) return;

    document.querySelectorAll('[data-def-unit]').forEach((b) => {
      b.classList.toggle('active', b.dataset.defUnit === defUnit);
    });

    const rows = DEF_SPECS
                     .map((spec) => {
                       const sub = model.items.filter((x) => x.defKey === spec.key);
                       return {
                         spec,
                         sub,
                         cls: sub.length,
                         raw: sub.reduce((a, x) => a + (x.size || 1), 0),
                         e1: model.primaryE1ByDef.get(spec.key) || 0,
                         e1Incl: new Set(sub.map((x) => x.e1 || x.tm)).size,
                         wiki: sub.filter((x) => x.wiki).length,
                         collatz: sub.filter((x) => x.collatz).length,
                         med: median(sub.filter((x) => x.log10Cum !== null).map((x) => x.log10Cum)),
                       };
                     })
                     .filter((r) => r.cls > 0);

    const formalSum = rows.filter((r) => r.spec.group === 'formal').reduce((a, r) => a + r[defUnit], 0);
    const openSum = rows.filter((r) => r.spec.group === 'open').reduce((a, r) => a + r[defUnit], 0);
    const total = defUnit === 'cls' ? model.totalCls : (defUnit === 'raw' ? model.totalRaw : model.totalE1);
    const unitWord = defUnit === 'cls' ? 'classes' : (defUnit === 'raw' ? 'raw TMs' : 'E1 orbits');

    if (subEl) {
      const fPct = total ? ((formalSum / total) * 100).toFixed(1) : '0.0';
      const oPct = total ? ((openSum / total) * 100).toFixed(1) : '0.0';
      subEl.textContent =
          `${formalSum.toLocaleString()} formal reduction classes (${fPct}%) + ${openSum.toLocaleString()} outside these seven classes (${oPct}%) = ${total.toLocaleString()} ${unitWord}`;
    }

    const svg = svgEl('svg', {
      viewBox: '0 0 264 264',
      width: '216',
      height: '216',
      role: 'img',
      'aria-label': 'Open holdouts by formal Lean 4 reduction class',
    });
    const cx = 132;
    const cy = 132;
    const innerEls = [];
    const outerEls = [];
    const rowEls = new Map();

    const innerParts = [
      {id: 'formal', label: 'Formal reduction class', v: formalSum, color: '#475569'},
      {id: 'open', label: 'Unclassified', v: openSum, color: '#be123c'},
    ];
    let aIn = -Math.PI / 2;
    for (const seg of innerParts) {
      if (seg.v <= 0 || total <= 0) continue;
      const sp = (seg.v / total) * Math.PI * 2;
      const p = svgEl('path', {d: arcPath(cx, cy, 48, 74, aIn, aIn + sp), fill: seg.color, opacity: '0.82'});
      const t = svgEl('title');
      t.textContent = `${seg.label}: ${seg.v.toLocaleString()} ${unitWord}`;
      p.appendChild(t);
      svg.appendChild(p);
      innerEls.push({el: p, id: seg.id});
      if (seg.v / total >= 0.08) {
        const mid = aIn + sp / 2;
        const lbl = svgEl('text', {
          x: (cx + 61 * Math.cos(mid)).toFixed(1),
          y: (cy + 61 * Math.sin(mid) + 4).toFixed(1),
          'text-anchor': 'middle',
          'font-size': '11.5',
          'font-weight': '700',
          fill: '#ffffff',
          'pointer-events': 'none',
        });
        lbl.textContent = seg.v.toLocaleString();
        svg.appendChild(lbl);
      }
      aIn += sp;
    }

    const cNum = svgEl('text', {
      x: cx,
      y: cy - 3,
      'text-anchor': 'middle',
      'font-size': '23',
      'font-weight': '700',
      'font-family': 'var(--font-mono)',
      fill: '#0d1318',
    });
    const cSub = svgEl('text', {
      x: cx,
      y: cy + 15,
      'text-anchor': 'middle',
      'font-size': '11.5',
      fill: '#52606d',
    });

    const applyHighlight = () => {
      const activeKey = defHover || defPinned;
      const activeRow = activeKey ? rows.find((r) => r.spec.key === activeKey) : null;

      for (const ie of innerEls) {
        ie.el.setAttribute('opacity', activeRow && activeRow.spec.group !== ie.id ? '0.24' : '0.82');
      }
      for (const oe of outerEls) {
        const isSel = activeKey === oe.key;
        const isDim = Boolean(activeKey) && !isSel;
        oe.el.setAttribute('d', arcPath(cx, cy, 78, isSel ? 126 : 120, oe.a0, oe.a1));
        oe.el.setAttribute('opacity', isDim ? '0.26' : '1');
      }
      rowEls.forEach((el, k) => {
        el.classList.toggle('active', k === activeKey);
        el.classList.toggle('dimmed', Boolean(activeKey) && k !== activeKey);
      });

      if (activeRow) {
        const hv = activeRow[defUnit];
        cNum.textContent = hv.toLocaleString();
        cSub.textContent = `${((hv / total) * 100).toFixed(1)}% · ${activeRow.spec.short}`;
      } else {
        cNum.textContent = total.toLocaleString();
        cSub.textContent = unitWord;
      }

      if (detEl) {
        detEl.replaceChildren();
        const p = document.createElement('div');
        if (activeRow) {
          const pinBadge = defPinned === activeRow.spec.key ? ' (pinned)' : '';
          p.innerHTML = `
            <strong>${activeRow.spec.label}</strong>${pinBadge} —
            <strong>${activeRow.cls} classes</strong> ·
            <strong>${activeRow.raw.toLocaleString()} raw TMs</strong> ·
            <strong>${activeRow.e1Incl} E1 orbits</strong> ·
            <strong>${activeRow.wiki} Wiki</strong> ·
            <strong>${activeRow.collatz} Collatz/pⁿ</strong> ·
            median <strong>${fmtPow10(activeRow.med)}</strong>.
            ${activeRow.spec.desc}
          `;
          detEl.appendChild(p);
          const chips = makeChipsRow(pickExemplars(activeRow.sub, 4), onInspectMachine);
          if (chips) detEl.appendChild(chips);
        } else {
          p.innerHTML = `
            Inner ring compares <strong>${formalSum.toLocaleString()} formal Lean reduction classes</strong> against
            <strong>${openSum.toLocaleString()} unclassified open holdouts</strong>.
            Hover or click any slice or legend row to pin it and launch its representative Turing machines.
          `;
          detEl.appendChild(p);
        }
      }
    };

    let aOut = -Math.PI / 2;
    for (const rr of rows) {
      const val = rr[defUnit];
      if (val <= 0 || total <= 0) continue;
      const a0 = aOut;
      const sp = (val / total) * Math.PI * 2;
      const a1 = a0 + sp;
      const path = svgEl('path', {d: arcPath(cx, cy, 78, 120, a0, a1), fill: rr.spec.color, opacity: '1'});
      path.style.cursor = 'pointer';
      path.addEventListener('mouseenter', () => {
        defHover = rr.spec.key;
        applyHighlight();
      });
      path.addEventListener('click', () => {
        defPinned = defPinned === rr.spec.key ? null : rr.spec.key;
        if (!defPinned) defHover = null;
        applyHighlight();
      });
      svg.appendChild(path);
      outerEls.push({key: rr.spec.key, el: path, a0, a1});
      if (val / total >= 0.075) {
        const mid = a0 + sp / 2;
        const lbl = svgEl('text', {
          x: (cx + 99 * Math.cos(mid)).toFixed(1),
          y: (cy + 99 * Math.sin(mid) + 4).toFixed(1),
          'text-anchor': 'middle',
          'font-size': '11.5',
          'font-weight': '700',
          fill: '#ffffff',
          'pointer-events': 'none',
        });
        lbl.textContent = String(val);
        svg.appendChild(lbl);
      }
      aOut += sp;
    }

    svg.appendChild(cNum);
    svg.appendChild(cSub);
    svg.addEventListener('mouseleave', () => {
      if (defHover !== null) {
        defHover = null;
        applyHighlight();
      }
    });
    svgWrap.replaceChildren(svg);

    const frag = document.createDocumentFragment();
    const hdr = document.createElement('div');
    hdr.className = 'legend-head';
    hdr.style.gridTemplateColumns = 'minmax(0,1fr) 44px 48px 50px';
    hdr.innerHTML =
        `<span>Lean Definition</span><span style="text-align:right;">${defUnit === 'cls' ? 'Cls' : (defUnit === 'raw' ? 'Raw' : 'E1')}</span><span style="text-align:right;">Share</span><span style="text-align:right;">Collatz</span>`;
    frag.appendChild(hdr);

    for (const rr of rows) {
      const v = rr[defUnit];
      const row = document.createElement('div');
      row.className = 'legend-row';
      row.style.gridTemplateColumns = 'minmax(0,1fr) 44px 48px 50px';
      row.innerHTML = `
        <span class="legend-name-cell"><span class="swatch" style="background:${rr.spec.color};"></span><span class="legend-name-text mono" title="${rr.spec.label}">${rr.spec.label}</span></span>
        <span class="num-cell" style="font-weight:700; color:var(--ink);">${v.toLocaleString()}</span>
        <span class="num-cell" style="color:var(--ink-muted);">${((v / total) * 100).toFixed(1)}%</span>
        <span class="num-cell" style="color:var(--ink-muted);">${rr.collatz}/${rr.cls}</span>
      `;
      row.addEventListener('mouseenter', () => {
        defHover = rr.spec.key;
        applyHighlight();
      });
      row.addEventListener('click', () => {
        defPinned = defPinned === rr.spec.key ? null : rr.spec.key;
        if (!defPinned) defHover = null;
        applyHighlight();
      });
      rowEls.set(rr.spec.key, row);
      frag.appendChild(row);
    }

    legWrap.replaceChildren(frag);
    legWrap.onmouseleave = () => {
      if (defHover !== null) {
        defHover = null;
        applyHighlight();
      }
    };
    applyHighlight();
  }

  document.querySelectorAll('[data-def-unit]').forEach((b) => {
    b.addEventListener('click', () => {
      defUnit = b.dataset.defUnit;
      defHover = null;
      renderDefDiagram();
    });
  });

  renderDefDiagram();
  return {model, redraw: renderDefDiagram};
}
