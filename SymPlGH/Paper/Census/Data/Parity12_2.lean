module

public import SymPlGH.Paper.Census.ParityCheck
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open ParityCheck PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem parity12_65 : (fourCheck (level12.getD 65 ⟨0, []⟩) && threeCheck (level12.getD 65 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity12_72 : (fourCheck (level12.getD 72 ⟨0, []⟩) && threeCheck (level12.getD 72 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity12_73 : (fourCheck (level12.getD 73 ⟨0, []⟩) && threeCheck (level12.getD 73 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity12_78 : (fourCheck (level12.getD 78 ⟨0, []⟩) && threeCheck (level12.getD 78 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity12_79 : (fourCheck (level12.getD 79 ⟨0, []⟩) && threeCheck (level12.getD 79 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity12_81 : (fourCheck (level12.getD 81 ⟨0, []⟩) && threeCheck (level12.getD 81 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity12_82 : (fourCheck (level12.getD 82 ⟨0, []⟩) && threeCheck (level12.getD 82 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity12_83 : (fourCheck (level12.getD 83 ⟨0, []⟩) && threeCheck (level12.getD 83 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity12_86 : (fourCheck (level12.getD 86 ⟨0, []⟩) && threeCheck (level12.getD 86 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity12_87 : (fourCheck (level12.getD 87 ⟨0, []⟩) && threeCheck (level12.getD 87 ⟨0, []⟩)) = true := by
  decide +kernel

end SymPlGH.Paper.Census
