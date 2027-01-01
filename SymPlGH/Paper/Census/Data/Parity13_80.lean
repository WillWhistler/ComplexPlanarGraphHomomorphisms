module

public import SymPlGH.Paper.Census.ParityCheck
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open ParityCheck PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem parity13_3411 : (fourCheck (level13.getD 3411 ⟨0, []⟩) && threeCheck (level13.getD 3411 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3412 : (fourCheck (level13.getD 3412 ⟨0, []⟩) && threeCheck (level13.getD 3412 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3413 : (fourCheck (level13.getD 3413 ⟨0, []⟩) && threeCheck (level13.getD 3413 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3417 : (fourCheck (level13.getD 3417 ⟨0, []⟩) && threeCheck (level13.getD 3417 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3419 : (fourCheck (level13.getD 3419 ⟨0, []⟩) && threeCheck (level13.getD 3419 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3421 : (fourCheck (level13.getD 3421 ⟨0, []⟩) && threeCheck (level13.getD 3421 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3431 : (fourCheck (level13.getD 3431 ⟨0, []⟩) && threeCheck (level13.getD 3431 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3433 : (fourCheck (level13.getD 3433 ⟨0, []⟩) && threeCheck (level13.getD 3433 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3434 : (fourCheck (level13.getD 3434 ⟨0, []⟩) && threeCheck (level13.getD 3434 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3435 : (fourCheck (level13.getD 3435 ⟨0, []⟩) && threeCheck (level13.getD 3435 ⟨0, []⟩)) = true := by
  decide +kernel

end SymPlGH.Paper.Census
