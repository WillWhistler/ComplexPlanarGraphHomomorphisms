module

public import SymPlGH.Paper.Census.ParityCheck
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open ParityCheck PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem parity13_2186 : (fourCheck (level13.getD 2186 ⟨0, []⟩) && threeCheck (level13.getD 2186 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2198 : (fourCheck (level13.getD 2198 ⟨0, []⟩) && threeCheck (level13.getD 2198 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2209 : (fourCheck (level13.getD 2209 ⟨0, []⟩) && threeCheck (level13.getD 2209 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2210 : (fourCheck (level13.getD 2210 ⟨0, []⟩) && threeCheck (level13.getD 2210 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2214 : (fourCheck (level13.getD 2214 ⟨0, []⟩) && threeCheck (level13.getD 2214 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2220 : (fourCheck (level13.getD 2220 ⟨0, []⟩) && threeCheck (level13.getD 2220 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2222 : (fourCheck (level13.getD 2222 ⟨0, []⟩) && threeCheck (level13.getD 2222 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2226 : (fourCheck (level13.getD 2226 ⟨0, []⟩) && threeCheck (level13.getD 2226 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2228 : (fourCheck (level13.getD 2228 ⟨0, []⟩) && threeCheck (level13.getD 2228 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2234 : (fourCheck (level13.getD 2234 ⟨0, []⟩) && threeCheck (level13.getD 2234 ⟨0, []⟩)) = true := by
  decide +kernel

end SymPlGH.Paper.Census
