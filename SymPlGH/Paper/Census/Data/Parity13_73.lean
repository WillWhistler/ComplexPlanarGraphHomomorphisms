module

public import SymPlGH.Paper.Census.ParityCheck
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open ParityCheck PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem parity13_3141 : (fourCheck (level13.getD 3141 ⟨0, []⟩) && threeCheck (level13.getD 3141 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3142 : (fourCheck (level13.getD 3142 ⟨0, []⟩) && threeCheck (level13.getD 3142 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3143 : (fourCheck (level13.getD 3143 ⟨0, []⟩) && threeCheck (level13.getD 3143 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3148 : (fourCheck (level13.getD 3148 ⟨0, []⟩) && threeCheck (level13.getD 3148 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3152 : (fourCheck (level13.getD 3152 ⟨0, []⟩) && threeCheck (level13.getD 3152 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3167 : (fourCheck (level13.getD 3167 ⟨0, []⟩) && threeCheck (level13.getD 3167 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3171 : (fourCheck (level13.getD 3171 ⟨0, []⟩) && threeCheck (level13.getD 3171 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3172 : (fourCheck (level13.getD 3172 ⟨0, []⟩) && threeCheck (level13.getD 3172 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3173 : (fourCheck (level13.getD 3173 ⟨0, []⟩) && threeCheck (level13.getD 3173 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3174 : (fourCheck (level13.getD 3174 ⟨0, []⟩) && threeCheck (level13.getD 3174 ⟨0, []⟩)) = true := by
  decide +kernel

end SymPlGH.Paper.Census
