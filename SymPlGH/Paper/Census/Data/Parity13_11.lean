module

public import SymPlGH.Paper.Census.ParityCheck
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open ParityCheck PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem parity13_430 : (fourCheck (level13.getD 430 ⟨0, []⟩) && threeCheck (level13.getD 430 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_437 : (fourCheck (level13.getD 437 ⟨0, []⟩) && threeCheck (level13.getD 437 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_457 : (fourCheck (level13.getD 457 ⟨0, []⟩) && threeCheck (level13.getD 457 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_462 : (fourCheck (level13.getD 462 ⟨0, []⟩) && threeCheck (level13.getD 462 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_465 : (fourCheck (level13.getD 465 ⟨0, []⟩) && threeCheck (level13.getD 465 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_470 : (fourCheck (level13.getD 470 ⟨0, []⟩) && threeCheck (level13.getD 470 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_479 : (fourCheck (level13.getD 479 ⟨0, []⟩) && threeCheck (level13.getD 479 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_482 : (fourCheck (level13.getD 482 ⟨0, []⟩) && threeCheck (level13.getD 482 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_483 : (fourCheck (level13.getD 483 ⟨0, []⟩) && threeCheck (level13.getD 483 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_485 : (fourCheck (level13.getD 485 ⟨0, []⟩) && threeCheck (level13.getD 485 ⟨0, []⟩)) = true := by
  decide +kernel

end SymPlGH.Paper.Census
