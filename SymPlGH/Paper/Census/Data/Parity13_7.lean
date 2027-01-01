module

public import SymPlGH.Paper.Census.ParityCheck
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open ParityCheck PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem parity13_285 : (fourCheck (level13.getD 285 ⟨0, []⟩) && threeCheck (level13.getD 285 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_290 : (fourCheck (level13.getD 290 ⟨0, []⟩) && threeCheck (level13.getD 290 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_291 : (fourCheck (level13.getD 291 ⟨0, []⟩) && threeCheck (level13.getD 291 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_293 : (fourCheck (level13.getD 293 ⟨0, []⟩) && threeCheck (level13.getD 293 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_296 : (fourCheck (level13.getD 296 ⟨0, []⟩) && threeCheck (level13.getD 296 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_297 : (fourCheck (level13.getD 297 ⟨0, []⟩) && threeCheck (level13.getD 297 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_299 : (fourCheck (level13.getD 299 ⟨0, []⟩) && threeCheck (level13.getD 299 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_308 : (fourCheck (level13.getD 308 ⟨0, []⟩) && threeCheck (level13.getD 308 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_309 : (fourCheck (level13.getD 309 ⟨0, []⟩) && threeCheck (level13.getD 309 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_315 : (fourCheck (level13.getD 315 ⟨0, []⟩) && threeCheck (level13.getD 315 ⟨0, []⟩)) = true := by
  decide +kernel

end SymPlGH.Paper.Census
