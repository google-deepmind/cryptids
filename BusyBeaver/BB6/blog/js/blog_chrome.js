// Copyright (c) 2026 Google LLC. All rights reserved.
// Released under Apache 2.0 license as described in the file LICENSE.

/**
 * Shared editorial blog chrome across index.html and post pages:
 *   - Sticky top navigation (automatically expands to a series dropdown once
 *     multiple posts are published)
 *   - Optional sidebar series list
 *   - Bottom post navigation pager
 *   - Home editorial post feed
 *   - Interactive glossary popovers
 */

import {BLOG_POSTS, getPostNeighbors} from './posts.js';

function esc(s) {
  return String(s ?? '')
      .replace(/&/g, '&amp;')
      .replace(/</g, '&lt;')
      .replace(/>/g, '&gt;')
      .replace(/"/g, '&quot;');
}

/**
 * Renders and binds the sticky top navigation bar.
 * @param {?string=} currentPostId Active post ID, or null on the home page.
 */
export function initTopNav(currentPostId = null) {
  const host = document.getElementById('blogTopNav');
  if (!host) return;

  const isHome = !currentPostId;
  const multiPost = BLOG_POSTS.length > 1;
  const activePost = BLOG_POSTS.find((p) => p.id === currentPostId) || null;
  const firstPost = BLOG_POSTS[0] || null;

  let navPostControl = '';
  if (multiPost) {
    const switcherLabel = activePost ?
        `Part ${activePost.num} of ${BLOG_POSTS.length} ▾` :
        `Posts (${BLOG_POSTS.length}) ▾`;
    const menuItems = BLOG_POSTS
                          .map((p) => {
                            const isCur = p.id === currentPostId;
                            return `
        <a class="series-menu-item${isCur ? ' current' : ''}" href="${esc(p.href)}">
          <span class="series-menu-num">${esc(p.num)}</span>
          <span class="series-menu-body">
            <span class="series-menu-title">${esc(p.shortTitle)}</span>
            <span class="series-menu-meta">${esc(p.author)} · ${esc(p.readTime)}</span>
          </span>
        </a>
      `;
                          })
                          .join('');
    navPostControl = `
      <div class="series-menu-wrap">
        <button type="button" class="nav-switcher-btn" id="seriesMenuBtn" aria-expanded="false" aria-haspopup="true">
          ${switcherLabel}
        </button>
        <div class="series-menu" id="seriesMenu" role="menu" aria-label="Blog post series">
          <div class="series-menu-head">
            <span>Series Index</span>
            <a href="./index.html">All posts →</a>
          </div>
          ${menuItems}
        </div>
      </div>
    `;
  } else if (firstPost) {
    navPostControl = isHome ?
        `<a class="nav-switcher-btn" href="${esc(firstPost.href)}">Part ${esc(firstPost.num)}: ${esc(firstPost.shortTitle)}</a>` :
        `<a class="nav-switcher-btn" href="./index.html">← Blog Home</a>`;
  }

  host.innerHTML = `
    <div class="nav-inner">
      <a class="nav-brand" href="./index.html">Mapping the BB(6) Frontier</a>

      <div class="nav-right">
        <div class="nav-links-row">
          <a class="nav-link${isHome ? ' active' : ''}" href="./index.html#posts">Posts</a>
          <a class="nav-link" href="./index.html#progress">Progress</a>
          <a class="nav-link" href="./index.html#about">About</a>
        </div>

        ${navPostControl}

        <div class="nav-ext-links">
          <a class="nav-link" href="https://github.com/google-deepmind/cryptids/tree/main/BusyBeaver/BB6" target="_blank" rel="noopener noreferrer">GitHub ↗</a>
          <a class="nav-link" href="https://arxiv.org/abs/2610.22603" target="_blank" rel="noopener noreferrer">arXiv ↗</a>
        </div>
      </div>
    </div>
  `;

  if (!multiPost) return;

  const btn = document.getElementById('seriesMenuBtn');
  const menu = document.getElementById('seriesMenu');
  if (!btn || !menu) return;

  const setOpen = (open) => {
    menu.classList.toggle('open', open);
    btn.setAttribute('aria-expanded', String(open));
  };

  btn.addEventListener('click', (e) => {
    e.stopPropagation();
    setOpen(!menu.classList.contains('open'));
  });
  document.addEventListener('click', (e) => {
    if (!menu.contains(e.target) && e.target !== btn) setOpen(false);
  });
  document.addEventListener('keydown', (e) => {
    if (e.key === 'Escape') setOpen(false);
  });
}

/**
 * Populates the sidebar series list when multiple posts are published.
 * @param {?string} currentPostId Active post ID to highlight.
 */
export function renderSidebarSeries(currentPostId) {
  const host = document.getElementById('sidebarSeries');
  if (!host) return;
  if (BLOG_POSTS.length <= 1) {
    host.style.display = 'none';
    return;
  }

  const items = BLOG_POSTS
                    .map((p) => {
                      const isCur = p.id === currentPostId;
                      return `
      <li>
        <a href="${esc(p.href)}" class="${isCur ? 'active' : ''}" ${isCur ? 'aria-current="page"' : ''}>
          <span class="toc-num">${esc(p.num)}</span>
          <span class="toc-series-text">
            <span>${esc(p.shortTitle)}</span>
            <span class="toc-series-author">${esc(p.author)}</span>
          </span>
        </a>
      </li>
    `;
                    })
                    .join('');

  host.innerHTML = `
    <div class="toc-title">In This Series</div>
    <ol class="toc-list toc-series-list">${items}</ol>
  `;
}

/**
 * Renders the bottom post navigation pager.
 * @param {?string} currentPostId Active post ID.
 */
export function renderPostPager(currentPostId) {
  const host = document.getElementById('postPager');
  if (!host) return;
  const {prev, next} = getPostNeighbors(currentPostId);

  const prevHtml = prev ? `
      <a href="${esc(prev.href)}">
        <span class="sub-pager-lbl">← Part ${esc(prev.num)} · ${esc(prev.author)}</span>
        <span class="sub-pager-title">${esc(prev.shortTitle)}</span>
      </a>
    ` :
                          `
      <a href="./index.html">
        <span class="sub-pager-lbl">← Blog Home</span>
        <span class="sub-pager-title">Mapping the BB(6) Frontier</span>
      </a>
    `;

  const nextHtml = next ? `
      <a href="${esc(next.href)}" style="text-align:right;">
        <span class="sub-pager-lbl">Part ${esc(next.num)} · ${esc(next.author)} →</span>
        <span class="sub-pager-title">${esc(next.shortTitle)}</span>
      </a>
    ` :
                          `
      <a href="https://github.com/google-deepmind/cryptids/tree/main/BusyBeaver/BB6/Accelerations" target="_blank" rel="noopener noreferrer" style="text-align:right;">
        <span class="sub-pager-lbl">Lean 4 Formalizations ↗</span>
        <span class="sub-pager-title">BusyBeaver/BB6/Accelerations/</span>
      </a>
    `;

  host.innerHTML = `${prevHtml}${nextHtml}`;
}

/**
 * Populates the home page editorial post feed from the post registry.
 * @param {string=} feedId DOM element ID of the feed container.
 */
export function initBlogFeed(feedId = 'blogFeed') {
  const feedEl = document.getElementById(feedId);
  if (!feedEl) return;

  feedEl.innerHTML = BLOG_POSTS
                         .map((p) => `
      <article class="post-entry">
        <div class="post-entry-meta">
          <span class="mono">Part ${esc(p.num)}</span>
          <span class="meta-dot">·</span>
          <span class="post-entry-author">${esc(p.author)}</span>
          <span class="meta-dot">·</span>
          <span>${esc(p.date)}</span>
          <span class="meta-dot">·</span>
          <span>${esc(p.readTime)}</span>
        </div>

        <h3 class="post-entry-title">
          <a href="${esc(p.href)}">${esc(p.title)}</a>
        </h3>

        <p class="post-entry-excerpt">${esc(p.excerpt)}</p>

        <div class="post-entry-foot">
          <span class="post-entry-stats">${esc(p.summaryMeta)}</span>
          <a class="post-entry-link" href="${esc(p.href)}">Read post →</a>
        </div>
      </article>
    `)
                         .join('');
}

/**
 * Attaches hover, focus, and click glossary popovers to `.gloss` elements.
 */
export function initGlossaryPopovers() {
  let popover = document.getElementById('glossPopover');
  if (!popover) {
    popover = document.createElement('div');
    popover.className = 'gloss-popover';
    popover.id = 'glossPopover';
    popover.setAttribute('role', 'tooltip');
    document.body.appendChild(popover);
  }

  const GLOSSARY = {
    'turing-machine': {
      title: 'n-state, 2-symbol Turing Machine',
      body:
          'A minimal abstract computer with an infinite tape of 0s and 1s, a read/write head, and n internal states dictating what to write, which way to move, and which state to enter next.',
    },
    'uncomputable': {
      title: 'Uncomputable Function',
      body:
          'No algorithm can compute BB(n) for every n: if one existed, it could solve Alan Turing’s Halting Problem by simulating every n-state program for BB(n) steps.',
    },
    'coq': {
      title: 'Coq (Rocq) Proof Assistant',
      body:
          'An interactive theorem prover whose small trusted kernel mathematically checks every logical step of a proof. Used by the bbchallenge community to certify BB(5) = 47,176,870.',
    },
    'tetration': {
      title: 'Tetration (10 ↑↑ 15)',
      body:
          'Knuth up-arrow notation for a power tower of fifteen 10s stacked on top of each other (10^(10^(...))), unimaginably larger than a googolplex.',
    },
    'holdout': {
      title: 'Holdout Machine',
      body:
          'A candidate Turing machine that survived every automated halting and non-halting decider and therefore still has an open halting status.',
    },
    'collatz-like': {
      title: 'Collatz-Like Map',
      body:
          'A piecewise arithmetic recurrence (analogous to the famous 3n+1 Collatz conjecture) that branches on integer remainders and resists general halting proofs.',
    },
    'lean4': {
      title: 'Lean 4 Theorem Prover',
      body:
          'A modern interactive proof assistant and programming language whose kernel machine-checks mathematical proofs and verified fast-forward simulators.',
    },
    'macro-step': {
      title: 'Verified Macro-Step',
      body:
          'A single compressed transition rule formally proved in Lean 4 to equal thousands—or 10^100+—elementary Turing machine steps at once.',
    },
    'cryptid': {
      title: 'Cryptid',
      body:
          'Busy Beaver folklore for a tiny Turing machine whose halting problem is equivalent to a notoriously hard open problem in mathematics (such as a Collatz-like iteration or group action).',
    },
    'odometer': {
      title: 'Mixed-Radix Odometer',
      body:
          'A tape pattern that counts upward or downward like a mechanical odometer with varying bases per digit, propagating carries across blocks.',
    },
    'zero-sorry': {
      title: '0-sorry Lean 4 Theorem',
      body:
          'A machine-checked proof verified by the Lean 4 kernel with zero unproved gaps (sorry) and zero custom axioms beyond standard foundations.',
    },
  };

  let pinnedEl = null;
  const show = (termEl) => {
    const key = termEl.dataset.gloss;
    const entry = GLOSSARY[key];
    if (!entry) return;
    popover.innerHTML = `<div class="gloss-popover-title">${entry.title}</div><div>${entry.body}</div>`;
    popover.classList.add('visible');
    const rect = termEl.getBoundingClientRect();
    const popW = popover.offsetWidth || 290;
    const popH = popover.offsetHeight || 90;
    const left = Math.min(window.innerWidth - popW - 14, Math.max(14, rect.left));
    let top = rect.top - popH - 10;
    if (top < 14) top = rect.bottom + 10;
    popover.style.left = `${left}px`;
    popover.style.top = `${top}px`;
  };

  const hide = () => {
    if (pinnedEl) return;
    popover.classList.remove('visible');
  };

  document.querySelectorAll('.gloss[data-gloss]').forEach((el) => {
    el.addEventListener('mouseenter', () => show(el));
    el.addEventListener('focus', () => show(el));
    el.addEventListener('mouseleave', hide);
    el.addEventListener('blur', () => {
      pinnedEl = null;
      popover.classList.remove('visible');
    });
    el.addEventListener('click', (e) => {
      e.preventDefault();
      e.stopPropagation();
      if (pinnedEl === el) {
        pinnedEl = null;
        popover.classList.remove('visible');
      } else {
        pinnedEl = el;
        show(el);
      }
    });
  });

  document.addEventListener('click', () => {
    if (pinnedEl) {
      pinnedEl = null;
      popover.classList.remove('visible');
    }
  });
}
