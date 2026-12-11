// Copyright (c) 2026 Google LLC. All rights reserved.
// Released under Apache 2.0 license as described in the file LICENSE.

/**
 * Headline Burn-Down Chart for Mapping the BB(6) Frontier.
 * Renders three curves (Undecided, Below threshold acceleration, Unclassified)
 * with direct right-edge labels, a logarithmic speedup dial, and hover scrubbing.
 */

function escapeHtml(s) {
  return String(s ?? '')
      .replace(/&/g, '&amp;')
      .replace(/</g, '&lt;')
      .replace(/>/g, '&gt;')
      .replace(/"/g, '&quot;');
}

function fmtShortDate(dateStr) {
  const MONTHS = ['Jan', 'Feb', 'Mar', 'Apr', 'May', 'Jun', 'Jul', 'Aug', 'Sep', 'Oct', 'Nov', 'Dec'];
  const parts = String(dateStr || '').split('/');
  if (parts.length === 3) {
    const m = parseInt(parts[1], 10) - 1;
    const d = parseInt(parts[2], 10);
    if (m >= 0 && m < 12 && !Number.isNaN(d)) return `${MONTHS[m]} ${d}`;
  }
  return dateStr;
}

function findAccelPoint(accelDaily, dateStr) {
  if (!accelDaily || !accelDaily.length) return null;
  let best = null;
  for (let i = 0; i < accelDaily.length; i++) {
    const e = accelDaily[i];
    if (e.date === dateStr) return e;
    if (e.date < dateStr) best = e;
    else break;
  }
  return best;
}

function fmtExpLabel(exp) {
  if (exp >= 1000000) return '1,000,000';
  if (exp >= 1000) return Math.round(exp).toLocaleString();
  return String(Math.round(exp));
}

function sliderToExp(logVal) {
  const raw = Math.pow(10, Number(logVal));
  if (raw <= 20) return Math.max(1, Math.round(raw));
  if (raw <= 200) return Math.round(raw / 5) * 5;
  if (raw <= 2000) return Math.round(raw / 50) * 50;
  if (raw <= 20000) return Math.round(raw / 500) * 500;
  if (raw <= 200000) return Math.round(raw / 5000) * 5000;
  return Math.min(1000000, Math.round(raw / 25000) * 25000);
}

export function initTimelineChart(data) {
  const timeline = data.timeline || [];
  const accelDaily = data.accel_daily || [];
  const accelMachines = data.accel_machines || [];
  const stageEl = document.getElementById('tlSvgStage');
  const dialEl = document.getElementById('accelExpDial');
  const tickBtns = Array.from(document.querySelectorAll('.dial-tick[data-dial-log]'));

  if (!stageEl || !timeline.length) {
    return {redraw: () => {}};
  }

  let currentExp = dialEl ? sliderToExp(dialEl.value) : 100;

  function syncDialUi(latestRemaining) {
    const expTxt = fmtExpLabel(currentExp);
    const setTxt = (id, v) => {
      const el = document.getElementById(id);
      if (el) el.textContent = v;
    };
    setTxt('headlineSubExp', expTxt);
    setTxt('accelKeyExp', expTxt);
    setTxt('accelKeyDescExp', expTxt);
    if (latestRemaining != null) setTxt('accelKeyCount', String(latestRemaining));
    const readout = document.getElementById('accelDialReadout');
    if (readout) readout.innerHTML = `10<sup>${escapeHtml(expTxt)}</sup>×`;

    const curLog = Math.log10(Math.max(1, currentExp));
    tickBtns.forEach((btn) => {
      const targetLog = Number(btn.dataset.dialLog);
      btn.classList.toggle('active', Math.abs(curLog - targetLog) < 0.08);
    });
  }

  function render() {
    const colBlue = '#1a73e8';
    const colAmber = '#d4820a';
    const colGreen = '#188038';
    const colGrid = 'rgba(15,23,42,0.08)';
    const colAxis = '#52606d';
    const colHalo = '#ffffff';

    const n = timeline.length;
    const latest = timeline[n - 1];
    const startAccelDate = accelDaily.length ? accelDaily[0].date : '2026/10/30';

    const accelSeries = timeline.map((pt, idx) => {
      if (pt.date < startAccelDate) return null;
      if (accelMachines.length) {
        let remaining = 0;
        for (let j = 0; j < accelMachines.length; j++) {
          const [decDt, accDt, lg] = accelMachines[j];
          if (decDt && decDt <= pt.date) continue;
          if (accDt && accDt <= pt.date && lg !== null && lg >= currentExp) continue;
          remaining++;
        }
        return {
          index: idx,
          date: pt.date,
          total: accelMachines.length,
          cleared: accelMachines.length - remaining,
          remaining,
        };
      }
      const ap = findAccelPoint(accelDaily, pt.date);
      if (!ap) return null;
      const tot = Number(ap.total || 608);
      const cleared = Number(ap.cum_ge_1e100_or_decided ?? 0);
      return {
        index: idx,
        date: pt.date,
        total: tot,
        cleared,
        remaining: Math.max(0, tot - cleared),
      };
    });
    const validAccel = accelSeries.filter(Boolean);
    const latestAccRem = validAccel.length ? validAccel[validAccel.length - 1].remaining : null;
    syncDialUi(latestAccRem);
    const undKeyEl = document.getElementById('undecidedKeyCount');
    if (undKeyEl) undKeyEl.textContent = String(latest.holdouts_undecided);
    const remKeyEl = document.getElementById('unclassifiedKeyCount');
    if (remKeyEl) remKeyEl.textContent = String(latest.holdouts_remaining);

    const width = 760;
    const height = 264;
    const padLeft = 44;
    const padRight = 46;
    const padTop = 18;
    const padBottom = 34;
    const plotW = width - padLeft - padRight;
    const plotH = height - padTop - padBottom;
    const maxVal = 800;

    const getX = (i) => padLeft + (n > 1 ? (i / (n - 1)) * plotW : plotW / 2);
    const getY = (v) => padTop + plotH - (v / maxVal) * plotH;

    const remPts = timeline.map((pt, i) => ({x: getX(i), y: getY(pt.holdouts_remaining), pt, i}));
    const undPts = timeline.map((pt, i) => ({x: getX(i), y: getY(pt.holdouts_undecided), pt, i}));
    const accelPts = validAccel.map((e) => ({x: getX(e.index), y: getY(e.remaining), e}));

    const remLineD = remPts.map((p, i) => `${i === 0 ? 'M' : 'L'} ${p.x.toFixed(1)} ${p.y.toFixed(1)}`).join(' ');
    const remAreaD = `${remLineD} L ${remPts[n - 1].x.toFixed(1)} ${(padTop + plotH).toFixed(1)} L ${remPts[0].x.toFixed(1)} ${(padTop + plotH).toFixed(1)} Z`;

    const undLineD = undPts.map((p, i) => `${i === 0 ? 'M' : 'L'} ${p.x.toFixed(1)} ${p.y.toFixed(1)}`).join(' ');
    let revRem = '';
    for (let i = n - 1; i >= 0; i--) {
      revRem += ` L ${remPts[i].x.toFixed(1)} ${remPts[i].y.toFixed(1)}`;
    }
    const classifiedBandD = `${undLineD}${revRem} Z`;

    const accelLineD = accelPts.length ?
        accelPts.map((p, i) => `${i === 0 ? 'M' : 'L'} ${p.x.toFixed(1)} ${p.y.toFixed(1)}`).join(' ') :
        '';

    const gridHtml = [0, 200, 400, 600, 800]
                         .map((val) => {
                           const y = getY(val);
                           return `
        <line x1="${padLeft}" y1="${y.toFixed(1)}" x2="${(padLeft + plotW).toFixed(1)}" y2="${y.toFixed(1)}"
              stroke="${colGrid}" stroke-dasharray="${val === 0 ? '' : '3 4'}" stroke-width="1"/>
        <text x="${padLeft - 10}" y="${(y + 3.5).toFixed(1)}" fill="${colAxis}"
              font-size="10.5" font-family="var(--font-mono)" text-anchor="end">${val}</text>
      `;
                         })
                         .join('');

    const tickIndices = Array.from(new Set([
      0,
      Math.round((n - 1) * 0.25),
      Math.round((n - 1) * 0.5),
      Math.round((n - 1) * 0.75),
      n - 1,
    ]));
    const dateTicksHtml = tickIndices
                              .map((i) => {
                                const x = getX(i);
                                const lbl = fmtShortDate(timeline[i].date);
                                return `
        <line x1="${x.toFixed(1)}" y1="${(padTop + plotH).toFixed(1)}" x2="${x.toFixed(1)}" y2="${(padTop + plotH + 5).toFixed(1)}"
              stroke="${colAxis}" stroke-opacity="0.4" stroke-width="1"/>
        <text x="${x.toFixed(1)}" y="${(padTop + plotH + 20).toFixed(1)}" fill="${colAxis}"
              font-size="10.5" font-family="var(--font-mono)" text-anchor="middle">${escapeHtml(lbl)}</text>
      `;
                              })
                              .join('');

    const endRem = remPts[n - 1];
    const endUnd = undPts[n - 1];
    const endAcc = accelPts.length ? accelPts[accelPts.length - 1] : null;

    let endLabelsHtml = `
      <circle cx="${endUnd.x.toFixed(1)}" cy="${endUnd.y.toFixed(1)}" r="4.5" fill="${colAmber}" stroke="${colHalo}" stroke-width="2"/>
      <text x="${(endUnd.x + 10).toFixed(1)}" y="${(endUnd.y + 4).toFixed(1)}" fill="${colAmber}" font-size="12" font-weight="700" font-family="var(--font-mono)">${latest.holdouts_undecided}*</text>

      <circle cx="${endRem.x.toFixed(1)}" cy="${endRem.y.toFixed(1)}" r="4.5" fill="${colBlue}" stroke="${colHalo}" stroke-width="2"/>
      <text x="${(endRem.x + 10).toFixed(1)}" y="${(endRem.y + 4).toFixed(1)}" fill="${colBlue}" font-size="12" font-weight="700" font-family="var(--font-mono)">${latest.holdouts_remaining}</text>
    `;

    if (endAcc) {
      endLabelsHtml += `
        <circle cx="${endAcc.x.toFixed(1)}" cy="${endAcc.y.toFixed(1)}" r="4.5" fill="${colGreen}" stroke="${colHalo}" stroke-width="2"/>
        <text x="${(endAcc.x + 10).toFixed(1)}" y="${(endAcc.y + 4).toFixed(1)}" fill="${colGreen}" font-size="12" font-weight="700" font-family="var(--font-mono)">${endAcc.e.remaining}</text>
      `;
    }

    const expAria = escapeHtml(fmtExpLabel(currentExp));
    stageEl.innerHTML = `
      <div class="tl-svg-wrap" id="tlSvgContainer">
        <svg viewBox="0 0 ${width} ${height}" style="width:100%; height:auto; display:block; overflow:visible;" role="img" aria-label="BB(6) Holdouts Undecided, Below 10^${expAria}x Acceleration, and Unclassified Over Time">
          <defs>
            <linearGradient id="blogRemGrad" x1="0" y1="0" x2="0" y2="1">
              <stop offset="0%" stop-color="${colAmber}" stop-opacity="0.18"/>
              <stop offset="100%" stop-color="${colAmber}" stop-opacity="0.02"/>
            </linearGradient>
          </defs>
          ${gridHtml}
          <path d="${classifiedBandD}" fill="rgba(212,130,10,0.12)"/>
          <path d="${remAreaD}" fill="url(#blogRemGrad)"/>
          <path d="${remLineD}" fill="none" stroke="${colBlue}" stroke-width="2.6" stroke-linejoin="round"/>
          <path d="${undLineD}" fill="none" stroke="${colAmber}" stroke-width="2.5" stroke-linejoin="round"/>
          ${accelLineD ? `<path d="${accelLineD}" fill="none" stroke="${colGreen}" stroke-width="2.4" stroke-linejoin="round"/>` : ''}

          <g id="tlCrosshairGroup" style="display:none; pointer-events:none;">
            <line id="tlCrosshairLine" x1="0" y1="${padTop}" x2="0" y2="${(padTop + plotH).toFixed(1)}"
                  stroke="${colAxis}" stroke-dasharray="3 3" stroke-width="1.2"/>
            <circle id="tlDotRem" r="4.8" fill="${colBlue}" stroke="${colHalo}" stroke-width="2"/>
            <circle id="tlDotUnd" r="4.8" fill="${colAmber}" stroke="${colHalo}" stroke-width="2"/>
            <circle id="tlDotAcc" r="4.8" fill="${colGreen}" stroke="${colHalo}" stroke-width="2" style="display:none;"/>
          </g>

          ${endLabelsHtml}
          ${dateTicksHtml}

          <rect id="tlScrubRect" x="${padLeft}" y="${padTop}" width="${plotW}" height="${plotH}"
                fill="transparent" style="cursor:crosshair;"/>
        </svg>
        <div class="tl-tooltip" id="tlTooltip"></div>
      </div>
    `;

    const svgWrap = document.getElementById('tlSvgContainer');
    const scrubRect = document.getElementById('tlScrubRect');
    const crossGrp = document.getElementById('tlCrosshairGroup');
    const crossLine = document.getElementById('tlCrosshairLine');
    const dotRem = document.getElementById('tlDotRem');
    const dotUnd = document.getElementById('tlDotUnd');
    const dotAcc = document.getElementById('tlDotAcc');
    const tooltip = document.getElementById('tlTooltip');

    const positionTooltip = (evt) => {
      if (!svgWrap || !tooltip) return;
      const rect = svgWrap.getBoundingClientRect();
      const x = evt.clientX - rect.left;
      const y = evt.clientY - rect.top;
      const tipW = tooltip.offsetWidth || 220;
      const tipH = tooltip.offsetHeight || 96;
      let left = x + 14;
      if (left + tipW > rect.width - 8) left = Math.max(8, x - tipW - 14);
      let top = y - 16;
      if (top + tipH > rect.height) top = Math.max(8, rect.height - tipH - 8);
      tooltip.style.left = `${left}px`;
      tooltip.style.top = `${Math.max(8, top)}px`;
    };

    if (scrubRect && svgWrap) {
      scrubRect.addEventListener('mousemove', (evt) => {
        const svg = svgWrap.querySelector('svg');
        const svgRect = svg.getBoundingClientRect();
        const svgX = ((evt.clientX - svgRect.left) / svgRect.width) * width;
        const frac = Math.max(0, Math.min(1, (svgX - padLeft) / plotW));
        const idx = Math.round(frac * (n - 1));
        const pt = timeline[idx];
        if (!pt) return;

        const rp = remPts[idx];
        const up = undPts[idx];
        const acc = accelSeries[idx];

        crossGrp.style.display = 'block';
        crossLine.setAttribute('x1', rp.x.toFixed(1));
        crossLine.setAttribute('x2', rp.x.toFixed(1));
        dotRem.setAttribute('cx', rp.x.toFixed(1));
        dotRem.setAttribute('cy', rp.y.toFixed(1));
        dotUnd.setAttribute('cx', up.x.toFixed(1));
        dotUnd.setAttribute('cy', up.y.toFixed(1));

        if (acc) {
          dotAcc.style.display = 'block';
          dotAcc.setAttribute('cx', rp.x.toFixed(1));
          dotAcc.setAttribute('cy', getY(acc.remaining).toFixed(1));
        } else {
          dotAcc.style.display = 'none';
        }

        const accRow = acc ?
            `<div style="display:flex; justify-content:space-between; gap:14px;"><span style="color:#6ee7b7;">Below 10<sup>${escapeHtml(fmtExpLabel(currentExp))}</sup>×</span><strong>${acc.remaining}</strong></div>` :
            '';

        tooltip.innerHTML = `
          <div style="font-weight:700; margin-bottom:5px; font-family:var(--font-mono); font-size:11.5px;">
            ${escapeHtml(fmtShortDate(pt.date))} <span style="font-weight:400; opacity:0.7;">(${pt.holdout_universe} scope)</span>
          </div>
          <div style="display:flex; justify-content:space-between; gap:14px;"><span style="color:#fcd34d;">Undecided</span><strong>${pt.holdouts_undecided}</strong></div>
          ${accRow}
          <div style="display:flex; justify-content:space-between; gap:14px;"><span style="color:#93c5fd;">Unclassified</span><strong>${pt.holdouts_remaining}</strong></div>
        `;
        tooltip.classList.add('visible');
        positionTooltip(evt);
      });

      scrubRect.addEventListener('mouseleave', () => {
        crossGrp.style.display = 'none';
        tooltip.classList.remove('visible');
      });
    }
  }

  if (dialEl) {
    dialEl.addEventListener('input', () => {
      currentExp = sliderToExp(dialEl.value);
      render();
    });
  }
  tickBtns.forEach((btn) => {
    btn.addEventListener('click', () => {
      const lv = Number(btn.dataset.dialLog);
      if (dialEl) dialEl.value = String(lv);
      currentExp = sliderToExp(lv);
      render();
    });
  });

  render();
  return {redraw: render};
}
