module

public import SymPlGH.Paper.Census.ParityCheck
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open ParityCheck PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem parity12_0 : (fourCheck (level12.getD 0 ⟨0, []⟩) && threeCheck (level12.getD 0 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity12_4 : (fourCheck (level12.getD 4 ⟨0, []⟩) && threeCheck (level12.getD 4 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity12_5 : (fourCheck (level12.getD 5 ⟨0, []⟩) && threeCheck (level12.getD 5 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity12_6 : (fourCheck (level12.getD 6 ⟨0, []⟩) && threeCheck (level12.getD 6 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity12_8 : (fourCheck (level12.getD 8 ⟨0, []⟩) && threeCheck (level12.getD 8 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity12_11 : (fourCheck (level12.getD 11 ⟨0, []⟩) && threeCheck (level12.getD 11 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity12_12 : (fourCheck (level12.getD 12 ⟨0, []⟩) && threeCheck (level12.getD 12 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity12_13 : (fourCheck (level12.getD 13 ⟨0, []⟩) && threeCheck (level12.getD 13 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity12_16 : (fourCheck (level12.getD 16 ⟨0, []⟩) && threeCheck (level12.getD 16 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity12_20 : (fourCheck (level12.getD 20 ⟨0, []⟩) && threeCheck (level12.getD 20 ⟨0, []⟩)) = true := by
  decide +kernel

end SymPlGH.Paper.Census
