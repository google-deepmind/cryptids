// Copyright (c) 2026 Google LLC. All rights reserved.
// Released under Apache 2.0 license as described in the file LICENSE.

/**
 * Central registry for the Mapping the BB(6) Frontier research blog series.
 *
 * Adding a new post:
 *   1. Create `<slug>.html` in this directory with `<body data-post-id="<id>">`.
 *   2. Add a matching entry to `BLOG_POSTS` below.
 *   3. The home post list, top navigation, sidebar series list, and bottom
 *      pagers update automatically.
 */

export const BLOG_POSTS = [
  {
    id: 'reductions',
    num: '01',
    href: './mapping.html',
    title: 'What Is There in BB(6)? Emergent Behaviors, Reductions, and Lifting',
    shortTitle: 'What Is There in BB(6)?',
    author: 'Marco',
    date: 'Dec 2026',
    readTime: '11 min read',
    summaryMeta: '465 reductions · 7 families · 80 resolved lifts',
    excerpt:
        'While trying to make progress on BB(6), we observed a wide range of complex behaviors. In this post, we show how behavioral reductions in Lean 4 turn these 6-state Turing machines into higher-level mathematical and computational systems, how they enable halting and non-halting proofs, and why some machines still seem out of reach for current mathematics.',
  },
];

/**
 * Returns the previous and next posts adjacent to the given post ID.
 * @param {?string} id Active post identifier.
 * @return {{prev: ?Object, next: ?Object, index: number}} Neighbor entries and
 *     zero-based index (-1 if not found).
 */
export function getPostNeighbors(id) {
  const idx = BLOG_POSTS.findIndex((p) => p.id === id);
  if (idx < 0) return {prev: null, next: null, index: -1};
  return {
    prev: idx > 0 ? BLOG_POSTS[idx - 1] : null,
    next: idx < BLOG_POSTS.length - 1 ? BLOG_POSTS[idx + 1] : null,
    index: idx,
  };
}
