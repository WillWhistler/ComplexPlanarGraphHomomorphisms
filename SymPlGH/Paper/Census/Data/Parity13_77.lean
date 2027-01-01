module

public import SymPlGH.Paper.Census.ParityCheck
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open ParityCheck PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem parity13_3290 : (fourCheck (level13.getD 3290 ⟨0, []⟩) && threeCheck (level13.getD 3290 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3291 : (fourCheck (level13.getD 3291 ⟨0, []⟩) && threeCheck (level13.getD 3291 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3294 : (fourCheck (level13.getD 3294 ⟨0, []⟩) && threeCheck (level13.getD 3294 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3295 : (fourCheck (level13.getD 3295 ⟨0, []⟩) && threeCheck (level13.getD 3295 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3299 : (fourCheck (level13.getD 3299 ⟨0, []⟩) && threeCheck (level13.getD 3299 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3300 : (fourCheck (level13.getD 3300 ⟨0, []⟩) && threeCheck (level13.getD 3300 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3302 : (fourCheck (level13.getD 3302 ⟨0, []⟩) && threeCheck (level13.getD 3302 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3303 : (fourCheck (level13.getD 3303 ⟨0, []⟩) && threeCheck (level13.getD 3303 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3305 : (fourCheck (level13.getD 3305 ⟨0, []⟩) && threeCheck (level13.getD 3305 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3308 : (fourCheck (level13.getD 3308 ⟨0, []⟩) && threeCheck (level13.getD 3308 ⟨0, []⟩)) = true := by
  decide +kernel

end SymPlGH.Paper.Census
