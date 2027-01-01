module

public import SymPlGH.Paper.Census.ParityCheck
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open ParityCheck PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem parity13_3205 : (fourCheck (level13.getD 3205 ⟨0, []⟩) && threeCheck (level13.getD 3205 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3207 : (fourCheck (level13.getD 3207 ⟨0, []⟩) && threeCheck (level13.getD 3207 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3208 : (fourCheck (level13.getD 3208 ⟨0, []⟩) && threeCheck (level13.getD 3208 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3211 : (fourCheck (level13.getD 3211 ⟨0, []⟩) && threeCheck (level13.getD 3211 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3220 : (fourCheck (level13.getD 3220 ⟨0, []⟩) && threeCheck (level13.getD 3220 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3224 : (fourCheck (level13.getD 3224 ⟨0, []⟩) && threeCheck (level13.getD 3224 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3227 : (fourCheck (level13.getD 3227 ⟨0, []⟩) && threeCheck (level13.getD 3227 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3231 : (fourCheck (level13.getD 3231 ⟨0, []⟩) && threeCheck (level13.getD 3231 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3236 : (fourCheck (level13.getD 3236 ⟨0, []⟩) && threeCheck (level13.getD 3236 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3237 : (fourCheck (level13.getD 3237 ⟨0, []⟩) && threeCheck (level13.getD 3237 ⟨0, []⟩)) = true := by
  decide +kernel

end SymPlGH.Paper.Census
