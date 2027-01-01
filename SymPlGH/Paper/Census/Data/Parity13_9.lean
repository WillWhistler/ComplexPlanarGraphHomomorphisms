module

public import SymPlGH.Paper.Census.ParityCheck
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open ParityCheck PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem parity13_356 : (fourCheck (level13.getD 356 ⟨0, []⟩) && threeCheck (level13.getD 356 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_359 : (fourCheck (level13.getD 359 ⟨0, []⟩) && threeCheck (level13.getD 359 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_364 : (fourCheck (level13.getD 364 ⟨0, []⟩) && threeCheck (level13.getD 364 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_365 : (fourCheck (level13.getD 365 ⟨0, []⟩) && threeCheck (level13.getD 365 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_375 : (fourCheck (level13.getD 375 ⟨0, []⟩) && threeCheck (level13.getD 375 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_379 : (fourCheck (level13.getD 379 ⟨0, []⟩) && threeCheck (level13.getD 379 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_386 : (fourCheck (level13.getD 386 ⟨0, []⟩) && threeCheck (level13.getD 386 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_387 : (fourCheck (level13.getD 387 ⟨0, []⟩) && threeCheck (level13.getD 387 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_390 : (fourCheck (level13.getD 390 ⟨0, []⟩) && threeCheck (level13.getD 390 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_393 : (fourCheck (level13.getD 393 ⟨0, []⟩) && threeCheck (level13.getD 393 ⟨0, []⟩)) = true := by
  decide +kernel

end SymPlGH.Paper.Census
