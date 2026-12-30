module

public import BusyBeaver.BB6.W28.Eqv
public import BusyBeaver.BB6.NonHalt.M_1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RAHHH

@[expose] public section

namespace BusyBeaver.M_1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0LBHHH

def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0LB---"

abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB

private theorem w28Target₃_eq_target : BB6.W28.target₃ = target := rfl

theorem is_not_halt : IsNotHalt target := by
  rw [← w28Target₃_eq_target, BB6.W28.isNotHalt_third_iff_second,
    BB6.W28.isNotHalt_second_iff_first]
  exact M_1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RAHHH.is_not_halt

end BusyBeaver.M_1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0LBHHH

end
