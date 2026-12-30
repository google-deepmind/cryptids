module

public import BusyBeaver.Basic
public import BusyBeaver.BB6.W28.Head
public import BusyBeaver.BB6.W28.Machine

@[expose] public section

namespace BusyBeaver.M_1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RAHHH

def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RA---"

abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB

private theorem w28Target_eq_target : BB6.W28.target = target := rfl

theorem is_not_halt : IsNotHalt target := by
  rw [← w28Target_eq_target]
  refine IsNotHalt.of_reachesPlus_invariant
    (P := fun c => ∃ n z, BB6.W28.readingFromFirst n = some z ∧ c = BB6.W28.config z)
    BB6.W28.first_run ⟨0, BB6.W28.firstStart, rfl, rfl⟩ ?_
  rintro c ⟨n, z, hz, rfl⟩
  obtain ⟨z', hz'⟩ := Option.ne_none_iff_exists'.1 (BB6.W28.w28Readings (n + 1))
  have hnext : BB6.W28.next z = some z' := by
    simpa [BB6.W28.readingFromFirst, hz] using hz'
  exact ⟨_, BB6.W28.next_run hnext, n + 1, z', hz', rfl⟩

end BusyBeaver.M_1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RAHHH

end
