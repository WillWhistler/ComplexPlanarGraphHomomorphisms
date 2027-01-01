module

public import SymPlGH.Paper.Census.ParityCheck
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open ParityCheck PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem parity13_3439 : (fourCheck (level13.getD 3439 ⟨0, []⟩) && threeCheck (level13.getD 3439 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3441 : (fourCheck (level13.getD 3441 ⟨0, []⟩) && threeCheck (level13.getD 3441 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3442 : (fourCheck (level13.getD 3442 ⟨0, []⟩) && threeCheck (level13.getD 3442 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3443 : (fourCheck (level13.getD 3443 ⟨0, []⟩) && threeCheck (level13.getD 3443 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3445 : (fourCheck (level13.getD 3445 ⟨0, []⟩) && threeCheck (level13.getD 3445 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3458 : (fourCheck (level13.getD 3458 ⟨0, []⟩) && threeCheck (level13.getD 3458 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3459 : (fourCheck (level13.getD 3459 ⟨0, []⟩) && threeCheck (level13.getD 3459 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3464 : (fourCheck (level13.getD 3464 ⟨0, []⟩) && threeCheck (level13.getD 3464 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3473 : (fourCheck (level13.getD 3473 ⟨0, []⟩) && threeCheck (level13.getD 3473 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3477 : (fourCheck (level13.getD 3477 ⟨0, []⟩) && threeCheck (level13.getD 3477 ⟨0, []⟩)) = true := by
  decide +kernel

end SymPlGH.Paper.Census
