module

public import SymPlGH.Paper.Census.ParityCheck
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open ParityCheck PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem parity13_318 : (fourCheck (level13.getD 318 ⟨0, []⟩) && threeCheck (level13.getD 318 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_328 : (fourCheck (level13.getD 328 ⟨0, []⟩) && threeCheck (level13.getD 328 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_332 : (fourCheck (level13.getD 332 ⟨0, []⟩) && threeCheck (level13.getD 332 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_334 : (fourCheck (level13.getD 334 ⟨0, []⟩) && threeCheck (level13.getD 334 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_337 : (fourCheck (level13.getD 337 ⟨0, []⟩) && threeCheck (level13.getD 337 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_347 : (fourCheck (level13.getD 347 ⟨0, []⟩) && threeCheck (level13.getD 347 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_349 : (fourCheck (level13.getD 349 ⟨0, []⟩) && threeCheck (level13.getD 349 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_351 : (fourCheck (level13.getD 351 ⟨0, []⟩) && threeCheck (level13.getD 351 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_352 : (fourCheck (level13.getD 352 ⟨0, []⟩) && threeCheck (level13.getD 352 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_355 : (fourCheck (level13.getD 355 ⟨0, []⟩) && threeCheck (level13.getD 355 ⟨0, []⟩)) = true := by
  decide +kernel

end SymPlGH.Paper.Census
