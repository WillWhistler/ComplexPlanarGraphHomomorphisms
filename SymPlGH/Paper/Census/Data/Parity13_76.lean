module

public import SymPlGH.Paper.Census.ParityCheck
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open ParityCheck PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem parity13_3239 : (fourCheck (level13.getD 3239 ⟨0, []⟩) && threeCheck (level13.getD 3239 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3244 : (fourCheck (level13.getD 3244 ⟨0, []⟩) && threeCheck (level13.getD 3244 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3247 : (fourCheck (level13.getD 3247 ⟨0, []⟩) && threeCheck (level13.getD 3247 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3249 : (fourCheck (level13.getD 3249 ⟨0, []⟩) && threeCheck (level13.getD 3249 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3253 : (fourCheck (level13.getD 3253 ⟨0, []⟩) && threeCheck (level13.getD 3253 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3254 : (fourCheck (level13.getD 3254 ⟨0, []⟩) && threeCheck (level13.getD 3254 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3262 : (fourCheck (level13.getD 3262 ⟨0, []⟩) && threeCheck (level13.getD 3262 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3263 : (fourCheck (level13.getD 3263 ⟨0, []⟩) && threeCheck (level13.getD 3263 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3266 : (fourCheck (level13.getD 3266 ⟨0, []⟩) && threeCheck (level13.getD 3266 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3275 : (fourCheck (level13.getD 3275 ⟨0, []⟩) && threeCheck (level13.getD 3275 ⟨0, []⟩)) = true := by
  decide +kernel

end SymPlGH.Paper.Census
