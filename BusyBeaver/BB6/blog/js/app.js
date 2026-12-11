// Copyright (c) 2026 Google LLC. All rights reserved.
// Released under Apache 2.0 license as described in the file LICENSE.

/**
 * Home page entry point for Mapping the BB(6) Frontier.
 * Mounts the shared top nav, editorial post list, glossary popovers, live
 * burn-down chart, summary pulse counts, and the 6-state TM inspector drawer.
 */

import {initBlogFeed, initGlossaryPopovers, initTopNav} from './blog_chrome.js';
import {initTimelineChart} from './timeline_chart.js';
import {createMachineInspector} from './tm_inspector.js';

function initReadingProgress() {
  const bar = document.getElementById('readingProgress');
  if (!bar) return;
  const onScroll = () => {
    const docH = document.documentElement.scrollHeight - window.innerHeight;
    const pct = docH > 0 ? Math.min(100, Math.max(0, (window.scrollY / docH) * 100)) : 0;
    bar.style.width = `${pct.toFixed(1)}%`;
  };
  window.addEventListener('scroll', onScroll, {passive: true});
  onScroll();
}

function initBibtexCopy() {
  const btn = document.getElementById('copyBibtexBtn');
  const pre = document.getElementById('bibtexPre');
  if (!btn || !pre) return;
  btn.addEventListener('click', () => {
    if (navigator.clipboard) {
      navigator.clipboard.writeText(pre.textContent.trim()).then(() => {
        btn.textContent = 'Copied BibTeX ✓';
        setTimeout(() => {
          btn.textContent = 'Copy BibTeX';
        }, 1600);
      });
    }
  });
}

function hydrateHeadlines(data) {
  const m = data.meta || {};
  const setTxt = (id, val) => {
    const el = document.getElementById(id);
    if (el) el.textContent = String(val);
  };

  const items = Array.isArray(data.items) ? data.items : [];
  const openTotal = items.length;
  const classifiedOpen = items.filter((x) => x.defKey && x.defKey !== 'open_ended').length;
  const gt1e100 = items.filter((x) => x.log10Cum != null && x.log10Cum >= 100).length;

  setTxt('kpiDecidedVal', `${m.decided_count ?? 111}`);
  setTxt(
      'kpiDecidedSub',
      `${m.decided_halt ?? 38} halting, ${m.decided_non_halt ?? 73} non-halting`);
  setTxt('kpiClassifiedVal', `${classifiedOpen} / ${openTotal}`);
  setTxt('kpiSpeedup100Val', `${gt1e100} / ${openTotal}`);
}

async function boot() {
  initTopNav(null);
  initBlogFeed('blogFeed');
  initReadingProgress();
  initGlossaryPopovers();
  initBibtexCopy();

  let data = window.__BB6_DATA__ || null;
  if (!data) {
    try {
      const resp = await fetch('./data/bb6_frontier.json', {cache: 'no-cache'});
      if (!resp.ok) throw new Error(`HTTP ${resp.status}`);
      data = await resp.json();
    } catch (err) {
      const el = document.getElementById('tlSvgStage');
      if (el) {
        const box = document.createElement('div');
        box.style.padding = '18px';
        box.style.color = 'var(--g-red-ink)';
        box.style.fontWeight = '600';
        const code = document.createElement('code');
        code.textContent = './data/bb6_frontier.json';
        box.append('Failed to load ', code, `: ${String(err)}.`);
        el.replaceChildren(box);
      }
      return;
    }
  }

  const inspector = createMachineInspector(data.items || []);

  initTimelineChart(data);
  hydrateHeadlines(data);

  document.querySelectorAll('[data-inspect-tm]').forEach((btn) => {
    btn.addEventListener('click', () => {
      inspector.open(btn.dataset.inspectTm);
    });
  });
}

document.addEventListener('DOMContentLoaded', boot);
