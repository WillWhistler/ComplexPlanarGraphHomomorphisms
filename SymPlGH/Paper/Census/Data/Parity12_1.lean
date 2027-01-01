module

public import SymPlGH.Paper.Census.ParityCheck
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open ParityCheck PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem parity12_23 : (fourCheck (level12.getD 23 ⟨0, []⟩) && threeCheck (level12.getD 23 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity12_26 : (fourCheck (level12.getD 26 ⟨0, []⟩) && threeCheck (level12.getD 26 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity12_34 : (fourCheck (level12.getD 34 ⟨0, []⟩) && threeCheck (level12.getD 34 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity12_43 : (fourCheck (level12.getD 43 ⟨0, []⟩) && threeCheck (level12.getD 43 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity12_44 : (fourCheck (level12.getD 44 ⟨0, []⟩) && threeCheck (level12.getD 44 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity12_49 : (fourCheck (level12.getD 49 ⟨0, []⟩) && threeCheck (level12.getD 49 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity12_54 : (fourCheck (level12.getD 54 ⟨0, []⟩) && threeCheck (level12.getD 54 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity12_55 : (fourCheck (level12.getD 55 ⟨0, []⟩) && threeCheck (level12.getD 55 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity12_58 : (fourCheck (level12.getD 58 ⟨0, []⟩) && threeCheck (level12.getD 58 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity12_59 : (fourCheck (level12.getD 59 ⟨0, []⟩) && threeCheck (level12.getD 59 ⟨0, []⟩)) = true := by
  decide +kernel

end SymPlGH.Paper.Census
