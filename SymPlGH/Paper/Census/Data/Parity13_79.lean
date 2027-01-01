module

public import SymPlGH.Paper.Census.ParityCheck
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open ParityCheck PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem parity13_3363 : (fourCheck (level13.getD 3363 ⟨0, []⟩) && threeCheck (level13.getD 3363 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3364 : (fourCheck (level13.getD 3364 ⟨0, []⟩) && threeCheck (level13.getD 3364 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3369 : (fourCheck (level13.getD 3369 ⟨0, []⟩) && threeCheck (level13.getD 3369 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3374 : (fourCheck (level13.getD 3374 ⟨0, []⟩) && threeCheck (level13.getD 3374 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3379 : (fourCheck (level13.getD 3379 ⟨0, []⟩) && threeCheck (level13.getD 3379 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3380 : (fourCheck (level13.getD 3380 ⟨0, []⟩) && threeCheck (level13.getD 3380 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3389 : (fourCheck (level13.getD 3389 ⟨0, []⟩) && threeCheck (level13.getD 3389 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3393 : (fourCheck (level13.getD 3393 ⟨0, []⟩) && threeCheck (level13.getD 3393 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3396 : (fourCheck (level13.getD 3396 ⟨0, []⟩) && threeCheck (level13.getD 3396 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3401 : (fourCheck (level13.getD 3401 ⟨0, []⟩) && threeCheck (level13.getD 3401 ⟨0, []⟩)) = true := by
  decide +kernel

end SymPlGH.Paper.Census
