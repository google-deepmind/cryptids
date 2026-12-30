module

public import BusyBeaver.Basic
public import BusyBeaver.BB6.W28.Defs

@[expose] public section

namespace BusyBeaver.BB6.W28

open Turing SixState

private theorem isHalt_iff_of_simulation {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]
    {M N : Machine Γ Λ} {P : Cfg Γ Λ → Prop} (h₀ : P (init []))
    (hsome : ∀ c c', P c → step M c = some c' → ReachesPlus N c c' ∧ P c')
    (hnone : ∀ c, P c → step M c = none → step N c = none) :
    IsHalt M ↔ IsHalt N := by
  constructor
  · rintro ⟨cfg, ⟨n, hn⟩, hstop⟩
    have key : ∀ n c, P c → multiStep M c n = some cfg → HaltsFrom N c := by
      intro n
      induction n with
      | zero =>
        intro c hc h
        obtain rfl := Option.some.inj h
        exact ⟨c, .refl N c,
          Option.isNone_iff_eq_none.2 (hnone c hc (Option.isNone_iff_eq_none.1 hstop))⟩
      | succ n ih =>
        intro c hc h
        rw [multiStep_succ] at h
        obtain ⟨c', hc', h'⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨hr, hp⟩ := hsome c c' hc hc'
        exact .of_reachesStar hr.to_star (ih c' hp h')
    exact key n _ h₀ hn
  · intro h
    by_contra hM
    have hN : NeverHaltsFrom N (init []) := by
      refine NeverHaltsFrom.of_reachesPlus_invariant
        (P := fun c => P c ∧ ¬HaltsFrom M c) ?_ ⟨h₀, hM⟩
      rintro c ⟨hc, hn⟩
      rcases hs : step M c with _ | c'
      · exact absurd ⟨c, .refl M c, Option.isNone_iff_eq_none.2 hs⟩ hn
      · obtain ⟨hr, hp⟩ := hsome c c' hc hs
        exact ⟨c', hr, hp, fun h' => hn (.of_reachesStar (ReachesStar.single hs) h')⟩
    obtain ⟨cfg, hreach, hstop⟩ := h
    have := hN cfg hreach
    simp [Option.isNone_iff_eq_none.1 hstop] at this

private theorem isHalt_iff_of_detour {M N : Machine (Fin 2) (Fin 6)} {p : Fin 6}
    (hp : p ≠ A)
    (hagree : ∀ q a, ¬(q = p ∧ a = 0) → N q a = M q a)
    (hM : M p 0 = some (some A, Stmt.write 1 Dir.right))
    (hinv : ∀ q a l r c', step M ⟨some q, ⟨a, l, r⟩⟩ = some c' → c'.q = some p →
      c'.tape.left.head = 1)
    (hdetour : ∀ l r : ListBlank (Fin 2),
      ReachesPlus N (Cfg.headRight p (l.cons 1) (r.cons 0))
        (Cfg.headRight A ((l.cons 1).cons 1) r)) :
    IsHalt M ↔ IsHalt N := by
  refine isHalt_iff_of_simulation (P := fun c => c.q = some p → c.tape.left.head = 1)
    (fun h => absurd (Option.some.inj h).symm hp) ?_ ?_
  · rintro ⟨_ | q, ⟨a, l, r⟩⟩ c' hc hs
    · cases hs
    refine ⟨?_, hinv q a l r c' hs⟩
    by_cases h : q = p ∧ a = 0
    · obtain ⟨rfl, rfl⟩ := h
      have hl : l = l.tail.cons 1 := by
        rw [← show l.head = 1 from hc rfl, ListBlank.cons_head_tail]
      have hstart : (⟨some q, ⟨0, l, r⟩⟩ : Cfg (Fin 2) (Fin 6)) =
          Cfg.headRight q l (r.cons 0) := by
        simp [Cfg.headRight]
      rw [hstart] at hs ⊢
      rw [step_headRight_right hM] at hs
      obtain rfl := Option.some.inj hs
      rw [hl]
      exact hdetour _ _
    · refine .single ?_
      rw [← hs]
      simp only [step, hagree q a h]
  · rintro ⟨_ | q, ⟨a, l, r⟩⟩ _ hs
    · rfl
    have h : ¬(q = p ∧ a = 0) := by
      rintro ⟨rfl, rfl⟩
      simp [step, hM] at hs
    rw [← hs]
    simp only [step, hagree q a h]

private theorem isHalt_first_iff_second : IsHalt target ↔ IsHalt target₂ := by
  refine isHalt_iff_of_detour (p := E) (by decide) ?_ rfl ?_ ?_
  · intro q a h
    fin_cases q <;> fin_cases a <;> first | rfl | exact absurd ⟨rfl, rfl⟩ h
  · intro q a l r c' hs hq
    fin_cases q <;> fin_cases a <;> cases hs <;>
      first | exact ListBlank.head_cons _ _ | cases hq
  · intro l r
    exact .head (step_headRight_left (q' := A) (b := 0) rfl _ _) <|
      .head (step_headLeft_right (q' := F) (b := 1) rfl _ _) <|
      .single (step_headRight_right (q' := A) (b := 1) rfl _ _)

private theorem isHalt_first_iff_third : IsHalt target ↔ IsHalt target₃ := by
  refine isHalt_iff_of_detour (p := F) (by decide) ?_ rfl ?_ ?_
  · intro q a h
    fin_cases q <;> fin_cases a <;> first | rfl | exact absurd ⟨rfl, rfl⟩ h
  · intro q a l r c' hs hq
    fin_cases q <;> fin_cases a <;> cases hs <;>
      first | exact ListBlank.head_cons _ _ | cases hq
  · intro l r
    exact .head (step_headRight_left (q' := B) (b := 0) rfl _ _) <|
      .head (step_headLeft_right (q' := E) (b := 1) rfl _ _) <|
      .single (step_headRight_right (q' := A) (b := 1) rfl _ _)

theorem isHalt_second_iff_first : IsHalt target₂ ↔ IsHalt target :=
  isHalt_first_iff_second.symm

theorem isHalt_third_iff_second : IsHalt target₃ ↔ IsHalt target₂ :=
  isHalt_first_iff_third.symm.trans isHalt_first_iff_second

private theorem isNotHalt_iff_not_isHalt (M : Machine (Fin 2) (Fin 6)) :
    IsNotHalt M ↔ ¬IsHalt M := by
  simp [IsNotHalt, IsHalt, Option.isSome_iff_ne_none]

theorem isNotHalt_second_iff_first : IsNotHalt target₂ ↔ IsNotHalt target := by
  rw [isNotHalt_iff_not_isHalt, isNotHalt_iff_not_isHalt, isHalt_second_iff_first]

theorem isNotHalt_third_iff_second : IsNotHalt target₃ ↔ IsNotHalt target₂ := by
  rw [isNotHalt_iff_not_isHalt, isNotHalt_iff_not_isHalt, isHalt_third_iff_second]

end BusyBeaver.BB6.W28
