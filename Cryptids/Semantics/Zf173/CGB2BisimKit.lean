/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Semantics.Zf173.CGB2BisimUnfold

/-!
# `BisimKit` from `SOpsKit` (`Cryptids.Semantics.Zf173.CGB2BisimKit`)

Assembles `bisimKit (k : SOpsKit) : BisimKit`. Constructive (no `Classical.choice` or `sorry`).
-/

@[expose] public section

namespace ConjectureMachines.Zf173.Logic

theorem bisimKit (k : SOpsKit) : BisimKit where
  hasFree_bisim := hasFree_foBisim
  hasFree_memQ := hasFree_foMemQ
  bisim_congr := fun _ _ _ _ _ hx hy => foBisim_congr hx hy
  memQ_congr := fun _ _ _ _ _ hx hy => foMemQ_congr hx hy
  memQ_intro := fun _ _ _ _ hs hb => foMemQ_intro hs hb
  memQ_elim := fun _ _ _ _ _ hΓ hθ hux huy hm hb => foMemQ_elim hΓ hθ hux huy hm hb
  refl := fun _ x => ND.weakenNil (bisim_refl_nil k x)
  symm := fun _ x y h => .impE (ND.weakenNil (bisim_symm_nil k x y)) h
  trans := fun _ x y z h1 h2 => .impE (.impE (ND.weakenNil (bisim_trans_nil k x y z)) h1) h2
  fwd := fun _ x y u v hvx hvy hvu hb hm =>
    .impE (.impE (ND.weakenNil (bisim_fwd_nil x y u v hvx hvy hvu)) hb) hm
  bwd := fun _ x y u v hux huy huv hb hm =>
    .impE (.impE (ND.weakenNil (bisim_bwd_nil x y u v hux huy huv)) hb) hm
  unfold := fun _ x y u v hxy hux huy hvx hvy huv h1 h2 =>
    .impE (.impE (ND.weakenNil (bisim_unfold_nil k x y u v hxy hux huy hvx hvy huv)) h1) h2

end ConjectureMachines.Zf173.Logic
