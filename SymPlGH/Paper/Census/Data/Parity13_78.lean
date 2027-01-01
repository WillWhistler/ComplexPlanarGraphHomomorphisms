module

public import SymPlGH.Paper.Census.ParityCheck
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open ParityCheck PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem parity13_3313 : (fourCheck (level13.getD 3313 ⟨0, []⟩) && threeCheck (level13.getD 3313 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3314 : (fourCheck (level13.getD 3314 ⟨0, []⟩) && threeCheck (level13.getD 3314 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3315 : (fourCheck (level13.getD 3315 ⟨0, []⟩) && threeCheck (level13.getD 3315 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3316 : (fourCheck (level13.getD 3316 ⟨0, []⟩) && threeCheck (level13.getD 3316 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3318 : (fourCheck (level13.getD 3318 ⟨0, []⟩) && threeCheck (level13.getD 3318 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3319 : (fourCheck (level13.getD 3319 ⟨0, []⟩) && threeCheck (level13.getD 3319 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3325 : (fourCheck (level13.getD 3325 ⟨0, []⟩) && threeCheck (level13.getD 3325 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3328 : (fourCheck (level13.getD 3328 ⟨0, []⟩) && threeCheck (level13.getD 3328 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3337 : (fourCheck (level13.getD 3337 ⟨0, []⟩) && threeCheck (level13.getD 3337 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3346 : (fourCheck (level13.getD 3346 ⟨0, []⟩) && threeCheck (level13.getD 3346 ⟨0, []⟩)) = true := by
  decide +kernel

end SymPlGH.Paper.Census
