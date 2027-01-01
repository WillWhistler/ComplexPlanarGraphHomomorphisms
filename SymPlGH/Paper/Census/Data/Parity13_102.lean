module

public import SymPlGH.Paper.Census.ParityCheck
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open ParityCheck PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem parity13_4304 : (fourCheck (level13.getD 4304 ⟨0, []⟩) && threeCheck (level13.getD 4304 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_4307 : (fourCheck (level13.getD 4307 ⟨0, []⟩) && threeCheck (level13.getD 4307 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_4312 : (fourCheck (level13.getD 4312 ⟨0, []⟩) && threeCheck (level13.getD 4312 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_4314 : (fourCheck (level13.getD 4314 ⟨0, []⟩) && threeCheck (level13.getD 4314 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_4321 : (fourCheck (level13.getD 4321 ⟨0, []⟩) && threeCheck (level13.getD 4321 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_4323 : (fourCheck (level13.getD 4323 ⟨0, []⟩) && threeCheck (level13.getD 4323 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_4324 : (fourCheck (level13.getD 4324 ⟨0, []⟩) && threeCheck (level13.getD 4324 ⟨0, []⟩)) = true := by
  decide +kernel

end SymPlGH.Paper.Census
