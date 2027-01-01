module

public import SymPlGH.Paper.Census.ParityCheck
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open ParityCheck PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem parity12_120 : (fourCheck (level12.getD 120 ⟨0, []⟩) && threeCheck (level12.getD 120 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity12_123 : (fourCheck (level12.getD 123 ⟨0, []⟩) && threeCheck (level12.getD 123 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity12_124 : (fourCheck (level12.getD 124 ⟨0, []⟩) && threeCheck (level12.getD 124 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity12_125 : (fourCheck (level12.getD 125 ⟨0, []⟩) && threeCheck (level12.getD 125 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity12_129 : (fourCheck (level12.getD 129 ⟨0, []⟩) && threeCheck (level12.getD 129 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity12_131 : (fourCheck (level12.getD 131 ⟨0, []⟩) && threeCheck (level12.getD 131 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity12_132 : (fourCheck (level12.getD 132 ⟨0, []⟩) && threeCheck (level12.getD 132 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity12_133 : (fourCheck (level12.getD 133 ⟨0, []⟩) && threeCheck (level12.getD 133 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity12_135 : (fourCheck (level12.getD 135 ⟨0, []⟩) && threeCheck (level12.getD 135 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity12_137 : (fourCheck (level12.getD 137 ⟨0, []⟩) && threeCheck (level12.getD 137 ⟨0, []⟩)) = true := by
  decide +kernel

end SymPlGH.Paper.Census
