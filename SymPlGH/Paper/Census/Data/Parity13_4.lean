module

public import SymPlGH.Paper.Census.ParityCheck
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open ParityCheck PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem parity13_162 : (fourCheck (level13.getD 162 ⟨0, []⟩) && threeCheck (level13.getD 162 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_165 : (fourCheck (level13.getD 165 ⟨0, []⟩) && threeCheck (level13.getD 165 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_166 : (fourCheck (level13.getD 166 ⟨0, []⟩) && threeCheck (level13.getD 166 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_168 : (fourCheck (level13.getD 168 ⟨0, []⟩) && threeCheck (level13.getD 168 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_171 : (fourCheck (level13.getD 171 ⟨0, []⟩) && threeCheck (level13.getD 171 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_176 : (fourCheck (level13.getD 176 ⟨0, []⟩) && threeCheck (level13.getD 176 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_179 : (fourCheck (level13.getD 179 ⟨0, []⟩) && threeCheck (level13.getD 179 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_183 : (fourCheck (level13.getD 183 ⟨0, []⟩) && threeCheck (level13.getD 183 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_185 : (fourCheck (level13.getD 185 ⟨0, []⟩) && threeCheck (level13.getD 185 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_186 : (fourCheck (level13.getD 186 ⟨0, []⟩) && threeCheck (level13.getD 186 ⟨0, []⟩)) = true := by
  decide +kernel

end SymPlGH.Paper.Census
