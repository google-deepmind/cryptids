module

public import BusyBeaver.Basic
public import BusyBeaver.Bridge
public import BusyBeaver.BB6.NonHalt.StackLadder.Closure
import Mathlib.Tactic.FinCases

namespace BusyBeaver.M_1RB1LC_1LAHHH_1LD0LA_1RE0LE_0RF1RE_1LB1RD

open Relation Turing BusyBeaver BusyBeaver.StackLadder

@[expose] public section

def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1LC_1LA---_1LD0LA_1RE0LE_0RF1RE_1LB1RD"

abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

end

private def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 2, Stmt.write 1 Dir.left)
  | 1, 0 => some (some 0, Stmt.write 1 Dir.left)
  | 1, 1 => none
  | 2, 0 => some (some 3, Stmt.write 1 Dir.left)
  | 2, 1 => some (some 0, Stmt.write 0 Dir.left)
  | 3, 0 => some (some 4, Stmt.write 1 Dir.right)
  | 3, 1 => some (some 4, Stmt.write 0 Dir.left)
  | 4, 0 => some (some 5, Stmt.write 0 Dir.right)
  | 4, 1 => some (some 4, Stmt.write 1 Dir.right)
  | 5, 0 => some (some 1, Stmt.write 1 Dir.left)
  | 5, 1 => some (some 3, Stmt.write 1 Dir.right)

private theorem target_eq_target_tm : target = target_tm := by
  funext q s
  fin_cases q <;> fin_cases s <;> rfl

private def encLeft : List ℕ → ListBlank (Fin 2)
  | [] => default
  | a :: L => ((encLeft L).cons 0) <+ (([1] : List (Fin 2)) ^ (a + 1))

private def encRight : List ℕ → ListBlank (Fin 2)
  | [] => default
  | d :: R => (([1] : List (Fin 2)) ^ (d + 1)) +> ((encRight R).cons 0)

private def cfg : StackCfg → Cfg (Fin 2) (Fin 6)
  | ⟨.A, L, R⟩ => ⟨some 2, ⟨0, encLeft R, encRight L⟩⟩
  | ⟨.B, L, R⟩ => ⟨some 3, ⟨0, encLeft R, encRight L⟩⟩
  | ⟨.C, L, R⟩ => ⟨some 4, ⟨0, encLeft R, encRight L⟩⟩
  | ⟨.E, L, R⟩ => ⟨some 1, ⟨0, encLeft R, encRight L⟩⟩

private theorem move_left {q q' : Fin 6} {h b : Fin 2} {l r : ListBlank (Fin 2)}
    {c : Cfg (Fin 2) (Fin 6)} (hm : target_tm q h = some (some q', Stmt.write b Dir.left))
    (hc : ⟨some q', ⟨l.head, l.tail, r.cons b⟩⟩ [target_tm]⊢* c) :
    (⟨some q, ⟨h, l, r⟩⟩ : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ c :=
  ReachesPlus.head (by simp [step, hm, Turing.Tape.write, Turing.Tape.move]) hc

private theorem move_right {q q' : Fin 6} {h b : Fin 2} {l r : ListBlank (Fin 2)}
    {c : Cfg (Fin 2) (Fin 6)} (hm : target_tm q h = some (some q', Stmt.write b Dir.right))
    (hc : ⟨some q', ⟨r.head, l.cons b, r.tail⟩⟩ [target_tm]⊢* c) :
    (⟨some q, ⟨h, l, r⟩⟩ : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ c :=
  ReachesPlus.head (by simp [step, hm, Turing.Tape.write, Turing.Tape.move]) hc

local macro "tape" : tactic => `(tactic|
  simp only [Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, default_head, default_tail])

local macro "go_left" : tactic => `(tactic| (
  first
  | refine move_left rfl ?_
  | refine ReachesPlus.to_star (move_left rfl ?_)
  try tape))

local macro "go_right" : tactic => `(tactic| (
  first
  | refine move_right rfl ?_
  | refine ReachesPlus.to_star (move_right rfl ?_)
  try tape))

private theorem encLeft_eq (L : List ℕ) : encLeft L = encRight L := by
  induction L with
  | nil => rfl
  | cons a L ih => rw [encLeft, encRight, ih]

private def under : ℕ → List ℕ → ListBlank (Fin 2)
  | 0, R => (encRight R).cons 0
  | d + 1, R => encRight (d :: R)

private theorem encRight_nil : encRight [] = default := rfl

private theorem encRight_cons (d : ℕ) (R : List ℕ) :
    encRight (d :: R) = (1 : Fin 2) >> under d R := by
  cases d <;> rfl

private theorem encRight_zero (L : List ℕ) :
    encRight (0 :: L) = (1 : Fin 2) >> (0 : Fin 2) >> encRight L :=
  rfl

private theorem encRight_succ (a : ℕ) (L : List ℕ) :
    encRight ((a + 1) :: L) = (1 : Fin 2) >> encRight (a :: L) :=
  rfl

private theorem encRight_bump (L : List ℕ) :
    encRight (bumpHead L) = (1 : Fin 2) >> encRight L := by
  cases L with
  | nil => rw [bumpHead, encRight_zero, encRight_nil, zero_cons_default]
  | cons a L => rfl

private theorem cfg_A (L R : List ℕ) :
    cfg ⟨.A, L, R⟩ = ⟨some 2, ⟨0, encRight R, encRight L⟩⟩ := by
  rw [cfg, encLeft_eq]

private theorem cfg_B (L R : List ℕ) :
    cfg ⟨.B, L, R⟩ = ⟨some 3, ⟨0, encRight R, encRight L⟩⟩ := by
  rw [cfg, encLeft_eq]

private theorem cfg_C (L R : List ℕ) :
    cfg ⟨.C, L, R⟩ = ⟨some 4, ⟨0, encRight R, encRight L⟩⟩ := by
  rw [cfg, encLeft_eq]

private theorem cfg_E (L R : List ℕ) :
    cfg ⟨.E, L, R⟩ = ⟨some 1, ⟨0, encRight R, encRight L⟩⟩ := by
  rw [cfg, encLeft_eq]

private theorem sim_A_nil (L : List ℕ) :
    (cfg ⟨.A, L, []⟩) [target_tm]⊢⁺ cfg ⟨.B, bumpHead L, []⟩ := by
  rw [cfg_A, cfg_B, encRight_bump, encRight_nil]
  go_left
  exact ReachesStar.refl _ _

private theorem sim_A_zero (L R : List ℕ) :
    (cfg ⟨.A, L, 0 :: R⟩) [target_tm]⊢⁺ cfg ⟨.E, bumpHead (bumpHead L), R⟩ := by
  rw [cfg_A, cfg_E, encRight_zero, encRight_bump, encRight_bump]
  go_left
  go_left
  go_right
  go_left
  exact ReachesStar.refl _ _

private theorem sim_A_succ (L R : List ℕ) (d : ℕ) :
    (cfg ⟨.A, L, (d + 1) :: R⟩) [target_tm]⊢⁺ cfg ⟨.C, bumpHead L, d :: R⟩ := by
  rw [cfg_A, cfg_C, encRight_succ, encRight_cons d R, encRight_bump]
  go_left
  go_left
  go_right
  exact ReachesStar.refl _ _

private theorem e_walk (a h : ℕ) (L T : List ℕ) :
    (⟨some 4, ⟨(encRight (a :: L)).head, encRight (h :: T), (encRight (a :: L)).tail⟩⟩ :
        Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺
      ⟨some 4, ⟨0, encRight ((h + a + 1) :: T), encRight L⟩⟩ := by
  induction a generalizing h with
  | zero =>
    rw [encRight_zero]
    tape
    go_right
    rw [← encRight_succ h T]
  | succ a ih =>
    rw [encRight_succ a L]
    tape
    go_right
    rw [← encRight_succ h T, show h + (a + 1) + 1 = h + 1 + a + 1 by omega]
    exact (ih (h + 1)).to_star

private theorem sim_B_cons (a h : ℕ) (L T R : List ℕ)
    (hR : encRight (h :: T) = (1 : Fin 2) >> encRight R) :
    (cfg ⟨.B, a :: L, R⟩) [target_tm]⊢⁺ cfg ⟨.C, L, (h + a + 1) :: T⟩ := by
  rw [cfg_B, cfg_C]
  go_right
  rw [← hR]
  exact (e_walk a h L T).to_star

private theorem sim_B_nil (R : List ℕ) :
    (cfg ⟨.B, [], R⟩) [target_tm]⊢⁺ cfg ⟨.C, [], bumpHead R⟩ := by
  rw [cfg_B, cfg_C, encRight_bump, encRight_nil]
  go_right
  exact ReachesStar.refl _ _

private theorem sim_C_nil (R : List ℕ) :
    (cfg ⟨.C, [], R⟩) [target_tm]⊢⁺ cfg ⟨.E, [0], R⟩ := by
  rw [cfg_C, cfg_E, encRight_zero, encRight_nil, zero_cons_default]
  go_right
  go_left
  exact ReachesStar.refl _ _

private theorem sim_C_zero (L R : List ℕ) :
    (cfg ⟨.C, 0 :: L, R⟩) [target_tm]⊢⁺ cfg ⟨.B, L, 0 :: R⟩ := by
  rw [cfg_C, cfg_B, encRight_zero, encRight_zero]
  go_right
  go_right
  exact ReachesStar.refl _ _

private theorem sim_C_one (L R : List ℕ) :
    (cfg ⟨.C, 1 :: L, R⟩) [target_tm]⊢⁺ cfg ⟨.E, bumpHead L, 0 :: R⟩ := by
  rw [cfg_C, cfg_E, encRight_succ, encRight_zero, encRight_zero, encRight_bump]
  go_right
  go_right
  go_left
  go_right
  go_right
  go_left
  exact ReachesStar.refl _ _

private theorem sim_C_two (a : ℕ) (L R : List ℕ) :
    (cfg ⟨.C, (a + 2) :: L, R⟩) [target_tm]⊢⁺ cfg ⟨.C, a :: L, 0 :: R⟩ := by
  rw [cfg_C, cfg_C, encRight_succ (a + 1), encRight_succ a, encRight_zero]
  go_right
  go_right
  go_left
  go_right
  exact ReachesStar.refl _ _

private theorem c_walk (d : ℕ) (L R : List ℕ) :
    (⟨some 2, ⟨(under d R).head, (under d R).tail, encRight L⟩⟩ : Cfg (Fin 2) (Fin 6))
      [target_tm]⊢*
      cfg (if d % 2 = 0 then ⟨.A, List.replicate (d / 2) 0 ++ L, R⟩
        else ⟨.E, List.replicate (d / 2) 0 ++ L, bumpHead R⟩) := by
  induction d using Nat.twoStepInduction generalizing L with
  | zero =>
    rw [ite_eq_left (by decide), Nat.zero_div, List.replicate_zero, List.nil_append, cfg_A, under]
    tape
    exact ReachesStar.refl _ _
  | one =>
    rw [ite_eq_right (by decide), show 1 / 2 = 0 by decide, List.replicate_zero, List.nil_append,
      cfg_E, under, encRight_zero, encRight_bump]
    tape
    go_left
    go_right
    exact ReachesStar.refl _ _
  | more d ih _ =>
    rw [Nat.add_mod_right, Nat.add_div_right _ Nat.two_pos, List.replicate_succ',
      List.append_assoc, List.singleton_append, under, encRight_succ d R,
      encRight_cons d R]
    tape
    go_left
    go_left
    rw [← encRight_zero L]
    exact ih (0 :: L)

private theorem sim_E (L R : List ℕ) (d : ℕ) :
    (cfg ⟨.E, L, d :: R⟩) [target_tm]⊢⁺
      cfg (if d % 2 = 0 then ⟨.A, List.replicate (d / 2) 0 ++ bumpHead (bumpHead L), R⟩
        else ⟨.E, List.replicate (d / 2) 0 ++ bumpHead (bumpHead L), bumpHead R⟩) := by
  have h := c_walk d (bumpHead (bumpHead L)) R
  rw [encRight_bump, encRight_bump] at h
  rw [cfg_E, encRight_cons d R]
  go_left
  go_left
  exact h

private theorem sim (s t : StackCfg) (h : next s = some t) :
    (cfg s) [target_tm]⊢⁺ cfg t := by
  obtain ⟨m, L, R⟩ := s
  cases m with
  | A =>
    rcases R with _ | ⟨_ | d, R⟩ <;> simp only [next, Option.some.injEq] at h <;> subst h
    · exact sim_A_nil L
    · exact sim_A_zero L R
    · exact sim_A_succ L R d
  | B =>
    rcases L with _ | ⟨a, L⟩
    · simp only [next, Option.some.injEq] at h
      subst h
      exact sim_B_nil R
    · rcases R with _ | ⟨d, R⟩ <;> simp only [next, Option.some.injEq] at h <;> subst h
      · have hR : encRight [0] = (1 : Fin 2) >> encRight [] := encRight_bump []
        simpa only [Nat.zero_add] using sim_B_cons a 0 L [] [] hR
      · rw [show a + d + 2 = d + 1 + a + 1 by omega]
        exact sim_B_cons a (d + 1) L R (d :: R) (encRight_succ d R)
  | C =>
    rcases L with _ | ⟨_ | _ | a, L⟩ <;> simp only [next, Option.some.injEq] at h <;> subst h
    · exact sim_C_nil R
    · exact sim_C_zero L R
    · exact sim_C_one L R
    · exact sim_C_two a L R
  | E =>
    rcases R with _ | ⟨d, R⟩
    · simp [next] at h
    · rw [next, ← apply_ite some, Option.some.injEq] at h
      subst h
      exact sim_E L R d

private theorem sim_plus {s t : StackCfg} (h : TransGen Step s t) :
    (cfg s) [target_tm]⊢⁺ cfg t := by
  induction h with
  | single h => exact sim _ _ h
  | tail _ h ih => exact ih.trans (sim _ _ h)

private theorem sim_star {s t : StackCfg} (h : ReflTransGen Step s t) :
    (cfg s) [target_tm]⊢* cfg t := by
  induction h with
  | refl => exact ReachesStar.refl _ _
  | tail _ h ih => exact ih.trans (sim _ _ h).to_star

private theorem init_reaches : (init []) [target_tm]⊢⁺ cfg ⟨.E, [], [0]⟩ := by
  change (⟨some 0, ⟨0, default, default⟩⟩ : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ _
  rw [cfg_E, encRight_zero, encRight_nil, zero_cons_default]
  go_right
  exact ReachesStar.refl _ _

private def run : ℕ → StackCfg → Option StackCfg
  | 0, s => some s
  | n + 1, s => (next s).bind (run n)

private theorem run_sound (n : ℕ) (s t : StackCfg) (h : run n s = some t) :
    ReflTransGen Step s t := by
  induction n generalizing s with
  | zero =>
    cases h
    exact ReflTransGen.refl
  | succ n ih =>
    rw [run, Option.bind_eq_some_iff] at h
    obtain ⟨u, hu, h⟩ := h
    exact ReflTransGen.head hu (ih u h)

private def startWord : List Bool :=
  [false, true, true, false, true, true, true, true, true, true, true, true, false, true, false,
   true, false, true, false, true, false, true, false, true, false, false, false, false, false,
   false, false, true, true, true, true, true, false, true, false, true, false, true, true, true,
   true, true, false, true, false, true, true, true, true, false, true, false, false, true, true,
   true, false, false, true, false, true, false, false, false, false, true, false, true, true,
   false, false, true, false, false, true, false, false, true, false, false, true, false, false,
   true, false, false, true, false, false, true, false, false, true, false, false]

private theorem start_mem :
    ∃ w, ReflTransGen Step ⟨.E, [], [0]⟩ (conf w) ∧ dfaX.accepts w = true :=
  ⟨startWord, run_sound 2431 _ _ (by decide +kernel), by decide +kernel⟩

public section

theorem is_not_halt : IsNotHalt target := by
  rw [target_eq_target_tm]
  obtain ⟨w, hw, hX⟩ := start_mem
  refine IsNotHalt.of_reachesPlus_invariant (c₀ := cfg (conf w))
    (P := fun c => ∃ v, c = cfg (conf v) ∧ Mem v)
    (init_reaches.trans_star (sim_star hw)).to_star ⟨w, rfl, Or.inl hX⟩ ?_
  rintro c ⟨v, rfl, hv⟩
  obtain ⟨v', hstep, hv'⟩ := mem_return v hv
  exact ⟨cfg (conf v'), sim_plus hstep, v', rfl, hv'⟩

end

end BusyBeaver.M_1RB1LC_1LAHHH_1LD0LA_1RE0LE_0RF1RE_1LB1RD
