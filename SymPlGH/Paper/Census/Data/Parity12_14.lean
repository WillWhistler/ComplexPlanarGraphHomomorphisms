module

public import SymPlGH.Paper.Census.ParityCheck
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open ParityCheck PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem parity12_435 : (fourCheck (level12.getD 435 ⟨0, []⟩) && threeCheck (level12.getD 435 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity12_437 : (fourCheck (level12.getD 437 ⟨0, []⟩) && threeCheck (level12.getD 437 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity12_439 : (fourCheck (level12.getD 439 ⟨0, []⟩) && threeCheck (level12.getD 439 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity12_440 : (fourCheck (level12.getD 440 ⟨0, []⟩) && threeCheck (level12.getD 440 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity12_443 : (fourCheck (level12.getD 443 ⟨0, []⟩) && threeCheck (level12.getD 443 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity12_446 : (fourCheck (level12.getD 446 ⟨0, []⟩) && threeCheck (level12.getD 446 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity12_452 : (fourCheck (level12.getD 452 ⟨0, []⟩) && threeCheck (level12.getD 452 ⟨0, []⟩)) = true := by
  decide +kernel

end SymPlGH.Paper.Census
