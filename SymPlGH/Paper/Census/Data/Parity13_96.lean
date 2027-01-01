module

public import SymPlGH.Paper.Census.ParityCheck
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open ParityCheck PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem parity13_4033 : (fourCheck (level13.getD 4033 ⟨0, []⟩) && threeCheck (level13.getD 4033 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_4042 : (fourCheck (level13.getD 4042 ⟨0, []⟩) && threeCheck (level13.getD 4042 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_4044 : (fourCheck (level13.getD 4044 ⟨0, []⟩) && threeCheck (level13.getD 4044 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_4046 : (fourCheck (level13.getD 4046 ⟨0, []⟩) && threeCheck (level13.getD 4046 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_4050 : (fourCheck (level13.getD 4050 ⟨0, []⟩) && threeCheck (level13.getD 4050 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_4065 : (fourCheck (level13.getD 4065 ⟨0, []⟩) && threeCheck (level13.getD 4065 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_4076 : (fourCheck (level13.getD 4076 ⟨0, []⟩) && threeCheck (level13.getD 4076 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_4080 : (fourCheck (level13.getD 4080 ⟨0, []⟩) && threeCheck (level13.getD 4080 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_4081 : (fourCheck (level13.getD 4081 ⟨0, []⟩) && threeCheck (level13.getD 4081 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_4087 : (fourCheck (level13.getD 4087 ⟨0, []⟩) && threeCheck (level13.getD 4087 ⟨0, []⟩)) = true := by
  decide +kernel

end SymPlGH.Paper.Census
