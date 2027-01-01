module

public import SymPlGH.Paper.Census.ParityCheck
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open ParityCheck PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem parity13_3526 : (fourCheck (level13.getD 3526 ⟨0, []⟩) && threeCheck (level13.getD 3526 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3532 : (fourCheck (level13.getD 3532 ⟨0, []⟩) && threeCheck (level13.getD 3532 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3535 : (fourCheck (level13.getD 3535 ⟨0, []⟩) && threeCheck (level13.getD 3535 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3541 : (fourCheck (level13.getD 3541 ⟨0, []⟩) && threeCheck (level13.getD 3541 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3543 : (fourCheck (level13.getD 3543 ⟨0, []⟩) && threeCheck (level13.getD 3543 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3557 : (fourCheck (level13.getD 3557 ⟨0, []⟩) && threeCheck (level13.getD 3557 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3564 : (fourCheck (level13.getD 3564 ⟨0, []⟩) && threeCheck (level13.getD 3564 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3572 : (fourCheck (level13.getD 3572 ⟨0, []⟩) && threeCheck (level13.getD 3572 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3573 : (fourCheck (level13.getD 3573 ⟨0, []⟩) && threeCheck (level13.getD 3573 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3574 : (fourCheck (level13.getD 3574 ⟨0, []⟩) && threeCheck (level13.getD 3574 ⟨0, []⟩)) = true := by
  decide +kernel

end SymPlGH.Paper.Census
