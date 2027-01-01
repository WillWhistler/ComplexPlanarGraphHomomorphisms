module

public import SymPlGH.Paper.Census.ParityCheck
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open ParityCheck PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem parity12_413 : (fourCheck (level12.getD 413 ⟨0, []⟩) && threeCheck (level12.getD 413 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity12_414 : (fourCheck (level12.getD 414 ⟨0, []⟩) && threeCheck (level12.getD 414 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity12_416 : (fourCheck (level12.getD 416 ⟨0, []⟩) && threeCheck (level12.getD 416 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity12_418 : (fourCheck (level12.getD 418 ⟨0, []⟩) && threeCheck (level12.getD 418 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity12_419 : (fourCheck (level12.getD 419 ⟨0, []⟩) && threeCheck (level12.getD 419 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity12_426 : (fourCheck (level12.getD 426 ⟨0, []⟩) && threeCheck (level12.getD 426 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity12_427 : (fourCheck (level12.getD 427 ⟨0, []⟩) && threeCheck (level12.getD 427 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity12_431 : (fourCheck (level12.getD 431 ⟨0, []⟩) && threeCheck (level12.getD 431 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity12_433 : (fourCheck (level12.getD 433 ⟨0, []⟩) && threeCheck (level12.getD 433 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity12_434 : (fourCheck (level12.getD 434 ⟨0, []⟩) && threeCheck (level12.getD 434 ⟨0, []⟩)) = true := by
  decide +kernel

end SymPlGH.Paper.Census
