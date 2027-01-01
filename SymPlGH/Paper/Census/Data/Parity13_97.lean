module

public import SymPlGH.Paper.Census.ParityCheck
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open ParityCheck PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem parity13_4091 : (fourCheck (level13.getD 4091 ⟨0, []⟩) && threeCheck (level13.getD 4091 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_4092 : (fourCheck (level13.getD 4092 ⟨0, []⟩) && threeCheck (level13.getD 4092 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_4094 : (fourCheck (level13.getD 4094 ⟨0, []⟩) && threeCheck (level13.getD 4094 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_4098 : (fourCheck (level13.getD 4098 ⟨0, []⟩) && threeCheck (level13.getD 4098 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_4110 : (fourCheck (level13.getD 4110 ⟨0, []⟩) && threeCheck (level13.getD 4110 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_4120 : (fourCheck (level13.getD 4120 ⟨0, []⟩) && threeCheck (level13.getD 4120 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_4123 : (fourCheck (level13.getD 4123 ⟨0, []⟩) && threeCheck (level13.getD 4123 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_4126 : (fourCheck (level13.getD 4126 ⟨0, []⟩) && threeCheck (level13.getD 4126 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_4127 : (fourCheck (level13.getD 4127 ⟨0, []⟩) && threeCheck (level13.getD 4127 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_4132 : (fourCheck (level13.getD 4132 ⟨0, []⟩) && threeCheck (level13.getD 4132 ⟨0, []⟩)) = true := by
  decide +kernel

end SymPlGH.Paper.Census
