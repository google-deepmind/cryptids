module

public import BusyBeaver.Basic
public import BusyBeaver.Bridge
public import BusyBeaver.BB6.NonHalt.StackLadder.Closure
import Mathlib.Tactic.FinCases

namespace BusyBeaver.M_1RB0RF_1LC0RC_0LD1LC_1RE1LB_1RFHHH_1LE1RA

open Relation Turing BusyBeaver BusyBeaver.StackLadder

@[expose] public section

def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RF_1LC0RC_0LD1LC_1RE1LB_1RF---_1LE1RA"

abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

end

private def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 5, Stmt.write 0 Dir.right)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.left)
  | 1, 1 => some (some 2, Stmt.write 0 Dir.right)
  | 2, 0 => some (some 3, Stmt.write 0 Dir.left)
  | 2, 1 => some (some 2, Stmt.write 1 Dir.left)
  | 3, 0 => some (some 4, Stmt.write 1 Dir.right)
  | 3, 1 => some (some 1, Stmt.write 1 Dir.left)
  | 4, 0 => some (some 5, Stmt.write 1 Dir.right)
  | 4, 1 => none
  | 5, 0 => some (some 4, Stmt.write 1 Dir.left)
  | 5, 1 => some (some 0, Stmt.write 1 Dir.right)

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
  | ⟨.A, L, R⟩ => ⟨some 0, ⟨0, encLeft L, encRight R⟩⟩
  | ⟨.B, L, R⟩ => ⟨some 1, ⟨0, encLeft L, encRight R⟩⟩
  | ⟨.C, L, R⟩ => ⟨some 2, ⟨0, encLeft L, encRight R⟩⟩
  | ⟨.E, L, R⟩ => ⟨some 4, ⟨0, encLeft L, encRight R⟩⟩

private theorem encLeft_nil : encLeft [] = default := rfl

private theorem encLeft_cons (a : ℕ) (L : List ℕ) :
    encLeft (a :: L) = ((encLeft L).cons 0) <+ (([1] : List (Fin 2)) ^ (a + 1)) := rfl

private theorem encRight_nil : encRight [] = default := rfl

private theorem encRight_cons (d : ℕ) (R : List ℕ) :
    encRight (d :: R) = (([1] : List (Fin 2)) ^ (d + 1)) +> ((encRight R).cons 0) := rfl

private theorem encLeft_cons_one (L : List ℕ) :
    (1 : Fin 2) >> encLeft L = encLeft (bumpHead L) := by
  cases L with
  | nil => simp [bumpHead, encLeft]
  | cons b L' => rfl

private theorem encRight_cons_one (R : List ℕ) :
    (1 : Fin 2) >> encRight R = encRight (bumpHead R) := by
  cases R with
  | nil => simp [bumpHead, encRight]
  | cons d R' => rfl

private theorem ones_left (s : ListBlank (Fin 2)) (n m : ℕ) :
    (s <+ (([1] : List (Fin 2)) ^ n)) <+ (([1] : List (Fin 2)) ^ m) =
      s <+ (([1] : List (Fin 2)) ^ (n + m)) := by
  rw [listblank_append_append, ← list_pow_add, Nat.add_comm]

local macro "tfinish" : tactic => `(tactic| (
  refine ⟨0, ?_⟩
  simp only [zero_cons_default, encLeft_nil, encRight_nil, encLeft_cons_one, encRight_cons_one,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, multiStep_zero]
  try rfl))

local macro "tstep" : tactic => `(tactic| (
  try refine stepPlus_stepStar ?_
  try simp only [listblank_append_cons, listblank_append_nil, Turing.ListBlank.head_cons,
    default_head]
  apply step_stepStar_stepPlus (by rfl)
  simp only [Turing.Tape.move, listblank_append_cons, listblank_append_nil,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, Tape.write,
    zero_cons_default, default_head, default_tail]))

local macro "texec" n:num : tactic => `(tactic| (
  iterate $n tstep
  tfinish))

private theorem af_walk_right (k : ℕ) (L : List ℕ) (r : ListBlank (Fin 2)) :
    ((encLeft L) {{(0 : Fin 6)}}> ((([1] : List (Fin 2)) ^ (2 * k)) +> r)) [target_tm]⊢*
    ((encLeft (List.replicate k 0 ++ L)) {{(0 : Fin 6)}}> r) := by
  induction k generalizing L r with
  | zero =>
    dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons,
      listblank_append_nil, List.append]
    exact ⟨0, rfl⟩
  | succ k ih =>
    have h_split : 2 * (k + 1) = 2 + 2 * k := by omega
    rw [h_split, ← pow_append_pow ([1] : List (Fin 2)) 2 (2 * k) r]
    have h1 : ((encLeft L) {{(0 : Fin 6)}}> ((([1] : List (Fin 2)) ^ 2) +>
        ((([1] : List (Fin 2)) ^ (2 * k)) +> r))) [target_tm]⊢⁺
        ((encLeft (0 :: L)) {{(0 : Fin 6)}}> ((([1] : List (Fin 2)) ^ (2 * k)) +> r)) := by
      rw [encLeft_cons 0 L]
      dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons,
        listblank_append_nil, List.append]
      texec 2
    refine stepStar_trans (stepPlus_stepStar h1) ?_
    refine stepStar_trans (ih (0 :: L) r) ?_
    have h_rep : List.replicate k 0 ++ (0 :: L) = List.replicate (k + 1) 0 ++ L := by
      rw [List.replicate_succ', List.append_assoc, List.singleton_append]
    rw [h_rep]

private theorem c_walk_left (k : ℕ) (l r : ListBlank (Fin 2)) :
    ((l <+ (([1] : List (Fin 2)) ^ k)) <{{(2 : Fin 6)}} r) [target_tm]⊢*
    (l <{{(2 : Fin 6)}} ((([1] : List (Fin 2)) ^ k) +> r)) := by
  induction k generalizing l r with
  | zero =>
    dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons,
      listblank_append_nil, List.append]
    exact ⟨0, rfl⟩
  | succ k ih =>
    rw [← ones_left l k 1]
    have h1 : (((l <+ (([1] : List (Fin 2)) ^ k)) <+ (([1] : List (Fin 2)) ^ 1))
        <{{(2 : Fin 6)}} r) [target_tm]⊢⁺
        ((l <+ (([1] : List (Fin 2)) ^ k)) <{{(2 : Fin 6)}} ((([1] : List (Fin 2)) ^ 1) +> r)) := by
      dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons,
        listblank_append_nil, List.append]
      texec 1
    refine stepStar_trans (stepPlus_stepStar h1) ?_
    refine stepStar_trans (ih l ((([1] : List (Fin 2)) ^ 1) +> r)) ?_
    rw [pow_append_pow]

private theorem rule_A_nil (L : List ℕ) :
    (cfg ⟨.A, L, []⟩) [target_tm]⊢⁺ cfg ⟨.B, bumpHead L, []⟩ := by
  dsimp only [cfg]
  rw [encRight_nil]
  texec 1

private theorem rule_A_zero (L R : List ℕ) :
    (cfg ⟨.A, L, 0 :: R⟩) [target_tm]⊢⁺ cfg ⟨.E, bumpHead (bumpHead L), R⟩ := by
  dsimp only [cfg]
  rw [encRight_cons 0 R]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil,
    List.append]
  texec 4

private theorem rule_A_succ (L R : List ℕ) (d : ℕ) :
    (cfg ⟨.A, L, (d + 1) :: R⟩) [target_tm]⊢⁺ cfg ⟨.C, bumpHead L, d :: R⟩ := by
  dsimp only [cfg]
  rw [encRight_cons (d + 1) R, encRight_cons d R]
  have hd : d + 1 + 1 = 1 + (d + 1) := by omega
  rw [hd, ← pow_append_pow ([1] : List (Fin 2)) 1 (d + 1) ((encRight R).cons 0)]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil,
    List.append]
  texec 3

private theorem rule_B_nil (R : List ℕ) :
    (cfg ⟨.B, [], R⟩) [target_tm]⊢⁺ cfg ⟨.C, [], bumpHead R⟩ := by
  dsimp only [cfg]
  rw [encLeft_nil]
  texec 1

private theorem rule_B_cons_nil (L : List ℕ) (a : ℕ) :
    (cfg ⟨.B, a :: L, []⟩) [target_tm]⊢⁺ cfg ⟨.C, L, [a + 1]⟩ := by
  dsimp only [cfg]
  rw [encLeft_cons a L, encRight_cons (a + 1) []]
  have h_pre : (⟨some 1,
      ⟨0, ((encLeft L).cons 0) <+ (([1] : List (Fin 2)) ^ (a + 1)), encRight []⟩⟩ :
        Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺
      ((((encLeft L).cons 0) <+ (([1] : List (Fin 2)) ^ (a + 1))) <{{(2 : Fin 6)}}
        ((([1] : List (Fin 2)) ^ 1) +> (encRight []).cons 0)) := by
    rw [encRight_nil]
    dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons,
      listblank_append_nil, List.append]
    texec 1
  refine stepPlus_stepStar_stepPlus h_pre ?_
  refine stepStar_trans (c_walk_left (a + 1) ((encLeft L).cons 0)
    ((([1] : List (Fin 2)) ^ 1) +> (encRight []).cons 0)) ?_
  rw [pow_append_pow]
  tfinish

private theorem rule_B_cons_cons (L R : List ℕ) (a d : ℕ) :
    (cfg ⟨.B, a :: L, d :: R⟩) [target_tm]⊢⁺ cfg ⟨.C, L, (a + d + 2) :: R⟩ := by
  dsimp only [cfg]
  rw [encLeft_cons a L, encRight_cons d R, encRight_cons (a + d + 2) R]
  have h_pre : (⟨some 1, ⟨0, ((encLeft L).cons 0) <+ (([1] : List (Fin 2)) ^ (a + 1)),
      (([1] : List (Fin 2)) ^ (d + 1)) +> (encRight R).cons 0⟩⟩ : Cfg (Fin 2) (Fin 6))
      [target_tm]⊢⁺
      ((((encLeft L).cons 0) <+ (([1] : List (Fin 2)) ^ (a + 1))) <{{(2 : Fin 6)}}
        ((([1] : List (Fin 2)) ^ 1) +>
          ((([1] : List (Fin 2)) ^ (d + 1)) +> (encRight R).cons 0))) := by
    dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons,
      listblank_append_nil, List.append]
    texec 1
  refine stepPlus_stepStar_stepPlus h_pre ?_
  refine stepStar_trans (c_walk_left (a + 1) ((encLeft L).cons 0)
    ((([1] : List (Fin 2)) ^ 1) +> ((([1] : List (Fin 2)) ^ (d + 1)) +> (encRight R).cons 0))) ?_
  rw [pow_append_pow, pow_append_pow]
  have h_sum : a + 1 + 1 + (d + 1) = a + d + 2 + 1 := by omega
  rw [h_sum]
  tfinish

private theorem rule_C_nil (R : List ℕ) :
    (cfg ⟨.C, [], R⟩) [target_tm]⊢⁺ cfg ⟨.E, [0], R⟩ := by
  dsimp only [cfg]
  rw [encLeft_nil, encLeft_cons 0 [], encLeft_nil]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil,
    List.append]
  texec 2

private theorem rule_C_zero (L R : List ℕ) :
    (cfg ⟨.C, 0 :: L, R⟩) [target_tm]⊢⁺ cfg ⟨.B, L, 0 :: R⟩ := by
  dsimp only [cfg]
  rw [encLeft_cons 0 L, encRight_cons 0 R]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil,
    List.append]
  texec 2

private theorem rule_C_one (L R : List ℕ) :
    (cfg ⟨.C, 1 :: L, R⟩) [target_tm]⊢⁺ cfg ⟨.E, bumpHead L, 0 :: R⟩ := by
  dsimp only [cfg]
  rw [encLeft_cons 1 L, encRight_cons 0 R]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil,
    List.append]
  texec 6

private theorem rule_C_add_two (L R : List ℕ) (a : ℕ) :
    (cfg ⟨.C, (a + 2) :: L, R⟩) [target_tm]⊢⁺ cfg ⟨.C, a :: L, 0 :: R⟩ := by
  dsimp only [cfg]
  rw [encLeft_cons (a + 2) L, encLeft_cons a L, encRight_cons 0 R]
  have ha : a + 2 + 1 = (a + 1) + 2 := by omega
  rw [ha, ← ones_left ((encLeft L).cons 0) (a + 1) 2]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil,
    List.append]
  texec 4

private theorem rule_E_even (L R : List ℕ) (k : ℕ) :
    (cfg ⟨.E, L, (2 * k) :: R⟩) [target_tm]⊢⁺
      cfg ⟨.A, List.replicate k 0 ++ bumpHead (bumpHead L), R⟩ := by
  dsimp only [cfg]
  rw [encRight_cons (2 * k) R]
  have hk : 2 * k + 1 = 1 + 2 * k := by omega
  rw [hk, ← pow_append_pow ([1] : List (Fin 2)) 1 (2 * k) ((encRight R).cons 0)]
  have h_pre : (⟨some 4, ⟨0, encLeft L,
      ((([1] : List (Fin 2)) ^ 1) +>
        ((([1] : List (Fin 2)) ^ (2 * k)) +> (encRight R).cons 0))⟩⟩ : Cfg (Fin 2) (Fin 6))
      [target_tm]⊢⁺
      ((encLeft (bumpHead (bumpHead L))) {{(0 : Fin 6)}}>
        ((([1] : List (Fin 2)) ^ (2 * k)) +> (encRight R).cons 0)) := by
    dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons,
      listblank_append_nil, List.append]
    texec 2
  refine stepPlus_stepStar_stepPlus h_pre ?_
  refine stepStar_trans (af_walk_right k (bumpHead (bumpHead L)) ((encRight R).cons 0)) ?_
  tfinish

private theorem rule_E_odd (L R : List ℕ) (k : ℕ) :
    (cfg ⟨.E, L, (2 * k + 1) :: R⟩) [target_tm]⊢⁺
      cfg ⟨.E, List.replicate k 0 ++ bumpHead (bumpHead L), bumpHead R⟩ := by
  dsimp only [cfg]
  rw [encRight_cons (2 * k + 1) R]
  have hk : 2 * k + 1 + 1 = 1 + (2 * k + 1) := by omega
  rw [hk, ← pow_append_pow ([1] : List (Fin 2)) 1 (2 * k + 1) ((encRight R).cons 0),
    ← pow_append_pow ([1] : List (Fin 2)) (2 * k) 1 ((encRight R).cons 0)]
  have h_pre : (⟨some 4, ⟨0, encLeft L,
      ((([1] : List (Fin 2)) ^ 1) +>
        ((([1] : List (Fin 2)) ^ (2 * k)) +>
          ((([1] : List (Fin 2)) ^ 1) +> (encRight R).cons 0)))⟩⟩ : Cfg (Fin 2) (Fin 6))
      [target_tm]⊢⁺
      ((encLeft (bumpHead (bumpHead L))) {{(0 : Fin 6)}}>
        ((([1] : List (Fin 2)) ^ (2 * k)) +>
          ((([1] : List (Fin 2)) ^ 1) +> (encRight R).cons 0))) := by
    dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons,
      listblank_append_nil, List.append]
    texec 2
  refine stepPlus_stepStar_stepPlus h_pre ?_
  refine stepStar_trans (af_walk_right k (bumpHead (bumpHead L))
    ((([1] : List (Fin 2)) ^ 1) +> (encRight R).cons 0)) ?_
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil,
    List.append]
  refine stepPlus_stepStar ?_
  texec 2

private theorem sim (s t : StackCfg) (h : next s = some t) :
    (cfg s) [target_tm]⊢⁺ cfg t := by
  obtain ⟨m, L, R⟩ := s
  cases m with
  | A =>
    rcases R with _ | ⟨_ | d, R⟩
    · obtain rfl := Option.some.inj h
      exact rule_A_nil L
    · obtain rfl := Option.some.inj h
      exact rule_A_zero L R
    · obtain rfl := Option.some.inj h
      exact rule_A_succ L R d
  | B =>
    rcases L with _ | ⟨a, L⟩
    · obtain rfl := Option.some.inj h
      exact rule_B_nil R
    · rcases R with _ | ⟨d, R⟩
      · obtain rfl := Option.some.inj h
        exact rule_B_cons_nil L a
      · obtain rfl := Option.some.inj h
        exact rule_B_cons_cons L R a d
  | C =>
    rcases L with _ | ⟨_ | _ | a, L⟩
    · obtain rfl := Option.some.inj h
      exact rule_C_nil R
    · obtain rfl := Option.some.inj h
      exact rule_C_zero L R
    · obtain rfl := Option.some.inj h
      exact rule_C_one L R
    · obtain rfl := Option.some.inj h
      exact rule_C_add_two L R a
  | E =>
    rcases R with _ | ⟨d, R⟩
    · simp [next] at h
    · simp only [next] at h
      split at h
      · obtain ⟨k, rfl⟩ : ∃ k, d = 2 * k := ⟨d / 2, by omega⟩
        obtain rfl := Option.some.inj h
        rw [Nat.mul_div_cancel_left k (by decide : 0 < 2)]
        exact rule_E_even L R k
      · obtain ⟨k, rfl⟩ : ∃ k, d = 2 * k + 1 := ⟨d / 2, by omega⟩
        obtain rfl := Option.some.inj h
        have hk : (2 * k + 1) / 2 = k := by omega
        rw [hk]
        exact rule_E_odd L R k

private theorem init_reaches : (init []) [target_tm]⊢⁺ cfg ⟨.B, [0], []⟩ := by
  dsimp only [cfg]
  rw [encLeft_cons, encLeft_nil, encRight_nil]
  dsimp only [HPow.hPow, List.replicate, List.flatten, listblank_append_cons, listblank_append_nil,
    List.append]
  texec 1

private def orbit : ℕ → StackCfg → Option StackCfg
  | 0, s => some s
  | n + 1, s => (next s).bind (orbit n)

private theorem reflTransGen_of_orbit (n : ℕ) (s t : StackCfg) (h : orbit n s = some t) :
    ReflTransGen Step s t := by
  induction n generalizing s with
  | zero =>
    obtain rfl := Option.some.inj h
    exact .refl
  | succ n ih =>
    obtain ⟨u, hu, ht⟩ := Option.bind_eq_some_iff.mp h
    exact .head hu (ih u ht)

private def startWord : List Bool :=
  [false, true, true, true, true, true, true, false, true, false, true, false, true, false, true,
   false, true, false, true, false, true, false, true, true, true, false, true, false, true, true,
   true, true, true, true, true, true, false, true, true, true, false, false, true, false, true,
   false, false, false, false, true, true, true, false, true, true, true, true, false, true, true,
   false, true, true, false, true, true, false, true, false, true, false, true, true, false, true,
   true, false, true, true, false, true, true, false, true, false, true, false, true, true, false,
   true, true, false, true, true, false, true, true, false, true, false, true, true, false, false,
   true, false, false, true, false, false, true, false, false, true, false, false, true, false,
   false, true, false, false, true, false, false, true, false, false]

private theorem start_mem :
    ∃ w, ReflTransGen Step ⟨.B, [0], []⟩ (conf w) ∧ dfaX.accepts w = true :=
  ⟨startWord, reflTransGen_of_orbit 5467 _ _ (by decide +kernel), by decide +kernel⟩

private theorem reachesPlus_of_transGen {s t : StackCfg} (h : TransGen Step s t) :
    (cfg s) [target_tm]⊢⁺ cfg t := by
  induction h with
  | single h => exact sim _ _ h
  | tail _ h ih => exact stepPlus_trans ih (sim _ _ h)

private theorem reachesStar_of_reflTransGen {s t : StackCfg} (h : ReflTransGen Step s t) :
    (cfg s) [target_tm]⊢* cfg t := by
  induction h with
  | refl => exact stepStar_refl _ _
  | tail _ h ih => exact stepStar_trans ih (stepPlus_stepStar (sim _ _ h))

public section

theorem is_not_halt : IsNotHalt target := by
  rw [target_eq_target_tm]
  obtain ⟨w, hw, hx⟩ := start_mem
  refine IsNotHalt.of_reachesPlus_invariant
    (P := fun c => ∃ v, c = cfg (conf v) ∧ Mem v) (c₀ := cfg (conf w))
    (stepStar_trans (stepPlus_stepStar init_reaches) (reachesStar_of_reflTransGen hw))
    ⟨w, rfl, Or.inl hx⟩ ?_
  rintro c ⟨v, rfl, hv⟩
  obtain ⟨v', h, hv'⟩ := mem_return v hv
  exact ⟨cfg (conf v'), reachesPlus_of_transGen h, v', rfl, hv'⟩

end

end BusyBeaver.M_1RB0RF_1LC0RC_0LD1LC_1RE1LB_1RFHHH_1LE1RA
