module

public import SymPlGH.Paper.Census.ParityCheck
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open ParityCheck PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem parity13_486 : (fourCheck (level13.getD 486 ⟨0, []⟩) && threeCheck (level13.getD 486 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_496 : (fourCheck (level13.getD 496 ⟨0, []⟩) && threeCheck (level13.getD 496 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_498 : (fourCheck (level13.getD 498 ⟨0, []⟩) && threeCheck (level13.getD 498 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_505 : (fourCheck (level13.getD 505 ⟨0, []⟩) && threeCheck (level13.getD 505 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_506 : (fourCheck (level13.getD 506 ⟨0, []⟩) && threeCheck (level13.getD 506 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_507 : (fourCheck (level13.getD 507 ⟨0, []⟩) && threeCheck (level13.getD 507 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_510 : (fourCheck (level13.getD 510 ⟨0, []⟩) && threeCheck (level13.getD 510 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_515 : (fourCheck (level13.getD 515 ⟨0, []⟩) && threeCheck (level13.getD 515 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_517 : (fourCheck (level13.getD 517 ⟨0, []⟩) && threeCheck (level13.getD 517 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_520 : (fourCheck (level13.getD 520 ⟨0, []⟩) && threeCheck (level13.getD 520 ⟨0, []⟩)) = true := by
  decide +kernel

end SymPlGH.Paper.Census
