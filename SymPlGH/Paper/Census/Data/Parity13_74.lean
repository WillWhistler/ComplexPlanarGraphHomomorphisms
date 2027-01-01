module

public import SymPlGH.Paper.Census.ParityCheck
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open ParityCheck PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem parity13_3180 : (fourCheck (level13.getD 3180 ⟨0, []⟩) && threeCheck (level13.getD 3180 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3183 : (fourCheck (level13.getD 3183 ⟨0, []⟩) && threeCheck (level13.getD 3183 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3184 : (fourCheck (level13.getD 3184 ⟨0, []⟩) && threeCheck (level13.getD 3184 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3189 : (fourCheck (level13.getD 3189 ⟨0, []⟩) && threeCheck (level13.getD 3189 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3190 : (fourCheck (level13.getD 3190 ⟨0, []⟩) && threeCheck (level13.getD 3190 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3192 : (fourCheck (level13.getD 3192 ⟨0, []⟩) && threeCheck (level13.getD 3192 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3193 : (fourCheck (level13.getD 3193 ⟨0, []⟩) && threeCheck (level13.getD 3193 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3194 : (fourCheck (level13.getD 3194 ⟨0, []⟩) && threeCheck (level13.getD 3194 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3195 : (fourCheck (level13.getD 3195 ⟨0, []⟩) && threeCheck (level13.getD 3195 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3201 : (fourCheck (level13.getD 3201 ⟨0, []⟩) && threeCheck (level13.getD 3201 ⟨0, []⟩)) = true := by
  decide +kernel

end SymPlGH.Paper.Census
