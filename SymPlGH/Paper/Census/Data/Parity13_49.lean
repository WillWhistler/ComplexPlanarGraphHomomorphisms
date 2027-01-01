module

public import SymPlGH.Paper.Census.ParityCheck
public import SymPlGH.Paper.Census.Data.ParityBig13_2178
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open ParityCheck PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem parity13_2143 : (fourCheck (level13.getD 2143 ⟨0, []⟩) && threeCheck (level13.getD 2143 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2152 : (fourCheck (level13.getD 2152 ⟨0, []⟩) && threeCheck (level13.getD 2152 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2156 : (fourCheck (level13.getD 2156 ⟨0, []⟩) && threeCheck (level13.getD 2156 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2157 : (fourCheck (level13.getD 2157 ⟨0, []⟩) && threeCheck (level13.getD 2157 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2161 : (fourCheck (level13.getD 2161 ⟨0, []⟩) && threeCheck (level13.getD 2161 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2166 : (fourCheck (level13.getD 2166 ⟨0, []⟩) && threeCheck (level13.getD 2166 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2169 : (fourCheck (level13.getD 2169 ⟨0, []⟩) && threeCheck (level13.getD 2169 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2170 : (fourCheck (level13.getD 2170 ⟨0, []⟩) && threeCheck (level13.getD 2170 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2185 : (fourCheck (level13.getD 2185 ⟨0, []⟩) && threeCheck (level13.getD 2185 ⟨0, []⟩)) = true := by
  decide +kernel

end SymPlGH.Paper.Census
