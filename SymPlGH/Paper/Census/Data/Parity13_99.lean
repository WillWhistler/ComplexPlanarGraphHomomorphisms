module

public import SymPlGH.Paper.Census.ParityCheck
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open ParityCheck PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem parity13_4176 : (fourCheck (level13.getD 4176 ⟨0, []⟩) && threeCheck (level13.getD 4176 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_4182 : (fourCheck (level13.getD 4182 ⟨0, []⟩) && threeCheck (level13.getD 4182 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_4188 : (fourCheck (level13.getD 4188 ⟨0, []⟩) && threeCheck (level13.getD 4188 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_4191 : (fourCheck (level13.getD 4191 ⟨0, []⟩) && threeCheck (level13.getD 4191 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_4201 : (fourCheck (level13.getD 4201 ⟨0, []⟩) && threeCheck (level13.getD 4201 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_4202 : (fourCheck (level13.getD 4202 ⟨0, []⟩) && threeCheck (level13.getD 4202 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_4205 : (fourCheck (level13.getD 4205 ⟨0, []⟩) && threeCheck (level13.getD 4205 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_4206 : (fourCheck (level13.getD 4206 ⟨0, []⟩) && threeCheck (level13.getD 4206 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_4212 : (fourCheck (level13.getD 4212 ⟨0, []⟩) && threeCheck (level13.getD 4212 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_4216 : (fourCheck (level13.getD 4216 ⟨0, []⟩) && threeCheck (level13.getD 4216 ⟨0, []⟩)) = true := by
  decide +kernel

end SymPlGH.Paper.Census
