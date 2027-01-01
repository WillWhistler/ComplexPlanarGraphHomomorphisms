module

public import SymPlGH.Paper.Census.ParityCheck
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open ParityCheck PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem parity13_126 : (fourCheck (level13.getD 126 ⟨0, []⟩) && threeCheck (level13.getD 126 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_129 : (fourCheck (level13.getD 129 ⟨0, []⟩) && threeCheck (level13.getD 129 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_130 : (fourCheck (level13.getD 130 ⟨0, []⟩) && threeCheck (level13.getD 130 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_134 : (fourCheck (level13.getD 134 ⟨0, []⟩) && threeCheck (level13.getD 134 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_136 : (fourCheck (level13.getD 136 ⟨0, []⟩) && threeCheck (level13.getD 136 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_137 : (fourCheck (level13.getD 137 ⟨0, []⟩) && threeCheck (level13.getD 137 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_144 : (fourCheck (level13.getD 144 ⟨0, []⟩) && threeCheck (level13.getD 144 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_149 : (fourCheck (level13.getD 149 ⟨0, []⟩) && threeCheck (level13.getD 149 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_150 : (fourCheck (level13.getD 150 ⟨0, []⟩) && threeCheck (level13.getD 150 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_153 : (fourCheck (level13.getD 153 ⟨0, []⟩) && threeCheck (level13.getD 153 ⟨0, []⟩)) = true := by
  decide +kernel

end SymPlGH.Paper.Census
