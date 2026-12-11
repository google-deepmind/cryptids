// Copyright (c) 2026 Google LLC. All rights reserved.
// Released under Apache 2.0 license as described in the file LICENSE.

/**
 * Shared client-side bootstrap for standalone BB(6) Frontier blog posts.
 */

import {initGlossaryPopovers, initTopNav, renderPostPager, renderSidebarSeries} from './blog_chrome.js';
import {initFrontierCharts} from './frontier_charts.js';
import {createMachineInspector} from './tm_inspector.js';

function initScrollAndToc() {
  const bar = document.getElementById('readingProgress');
  const tocLinks = Array.from(
      document.querySelectorAll('.toc-list:not(.toc-series-list) a[href^="#"]'));
  const sections = tocLinks
                       .map((a) => ({
                              link: a,
                              el: document.querySelector(a.getAttribute('href')),
                            }))
                       .filter((s) => s.el);

  const onScroll = () => {
    const docH = document.documentElement.scrollHeight - window.innerHeight;
    const pct = docH > 0 ? Math.min(100, Math.max(0, (window.scrollY / docH) * 100)) : 0;
    if (bar) bar.style.width = `${pct.toFixed(1)}%`;

    let active = sections[0];
    for (const s of sections) {
      if (s.el.getBoundingClientRect().top <= 160) active = s;
    }
    if (active) {
      for (const s of sections) {
        s.link.classList.toggle('active', s === active);
      }
    }
  };

  window.addEventListener('scroll', onScroll, {passive: true});
  onScroll();
}

async function bootPost() {
  const postId = document.body.dataset.postId || null;
  initTopNav(postId);
  renderSidebarSeries(postId);
  renderPostPager(postId);
  initGlossaryPopovers();
  initScrollAndToc();

  let data = window.__BB6_DATA__ || null;
  if (!data) {
    try {
      const resp = await fetch('./data/bb6_frontier.json', {cache: 'no-cache'});
      if (resp.ok) data = await resp.json();
    } catch (_) {
      // Non-fatal: static prose and tables still render cleanly.
    }
  }

  if (data && Array.isArray(data.items)) {
    const inspector = createMachineInspector(data.items);
    initFrontierCharts(data, (item) => inspector.open(item));

    document.querySelectorAll('[data-inspect-tm]').forEach((btn) => {
      btn.addEventListener('click', () => {
        inspector.open(btn.dataset.inspectTm);
      });
    });
  }
}

document.addEventListener('DOMContentLoaded', bootPost);
