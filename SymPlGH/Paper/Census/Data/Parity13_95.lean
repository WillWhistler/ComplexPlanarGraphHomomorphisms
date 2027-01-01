module

public import SymPlGH.Paper.Census.ParityCheck
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open ParityCheck PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem parity13_4004 : (fourCheck (level13.getD 4004 ⟨0, []⟩) && threeCheck (level13.getD 4004 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_4013 : (fourCheck (level13.getD 4013 ⟨0, []⟩) && threeCheck (level13.getD 4013 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_4014 : (fourCheck (level13.getD 4014 ⟨0, []⟩) && threeCheck (level13.getD 4014 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_4020 : (fourCheck (level13.getD 4020 ⟨0, []⟩) && threeCheck (level13.getD 4020 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_4021 : (fourCheck (level13.getD 4021 ⟨0, []⟩) && threeCheck (level13.getD 4021 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_4022 : (fourCheck (level13.getD 4022 ⟨0, []⟩) && threeCheck (level13.getD 4022 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_4025 : (fourCheck (level13.getD 4025 ⟨0, []⟩) && threeCheck (level13.getD 4025 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_4026 : (fourCheck (level13.getD 4026 ⟨0, []⟩) && threeCheck (level13.getD 4026 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_4028 : (fourCheck (level13.getD 4028 ⟨0, []⟩) && threeCheck (level13.getD 4028 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_4030 : (fourCheck (level13.getD 4030 ⟨0, []⟩) && threeCheck (level13.getD 4030 ⟨0, []⟩)) = true := by
  decide +kernel

end SymPlGH.Paper.Census
