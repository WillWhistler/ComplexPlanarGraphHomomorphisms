module

public import SymPlGH.Paper.Census.ParityCheck
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open ParityCheck PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem parity12_89 : (fourCheck (level12.getD 89 ⟨0, []⟩) && threeCheck (level12.getD 89 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity12_92 : (fourCheck (level12.getD 92 ⟨0, []⟩) && threeCheck (level12.getD 92 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity12_94 : (fourCheck (level12.getD 94 ⟨0, []⟩) && threeCheck (level12.getD 94 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity12_99 : (fourCheck (level12.getD 99 ⟨0, []⟩) && threeCheck (level12.getD 99 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity12_106 : (fourCheck (level12.getD 106 ⟨0, []⟩) && threeCheck (level12.getD 106 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity12_108 : (fourCheck (level12.getD 108 ⟨0, []⟩) && threeCheck (level12.getD 108 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity12_111 : (fourCheck (level12.getD 111 ⟨0, []⟩) && threeCheck (level12.getD 111 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity12_112 : (fourCheck (level12.getD 112 ⟨0, []⟩) && threeCheck (level12.getD 112 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity12_113 : (fourCheck (level12.getD 113 ⟨0, []⟩) && threeCheck (level12.getD 113 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity12_115 : (fourCheck (level12.getD 115 ⟨0, []⟩) && threeCheck (level12.getD 115 ⟨0, []⟩)) = true := by
  decide +kernel

end SymPlGH.Paper.Census
