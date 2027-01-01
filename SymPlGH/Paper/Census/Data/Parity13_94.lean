module

public import SymPlGH.Paper.Census.ParityCheck
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open ParityCheck PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem parity13_3962 : (fourCheck (level13.getD 3962 ⟨0, []⟩) && threeCheck (level13.getD 3962 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3974 : (fourCheck (level13.getD 3974 ⟨0, []⟩) && threeCheck (level13.getD 3974 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3977 : (fourCheck (level13.getD 3977 ⟨0, []⟩) && threeCheck (level13.getD 3977 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3979 : (fourCheck (level13.getD 3979 ⟨0, []⟩) && threeCheck (level13.getD 3979 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3984 : (fourCheck (level13.getD 3984 ⟨0, []⟩) && threeCheck (level13.getD 3984 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3985 : (fourCheck (level13.getD 3985 ⟨0, []⟩) && threeCheck (level13.getD 3985 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3990 : (fourCheck (level13.getD 3990 ⟨0, []⟩) && threeCheck (level13.getD 3990 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3991 : (fourCheck (level13.getD 3991 ⟨0, []⟩) && threeCheck (level13.getD 3991 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3994 : (fourCheck (level13.getD 3994 ⟨0, []⟩) && threeCheck (level13.getD 3994 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_4000 : (fourCheck (level13.getD 4000 ⟨0, []⟩) && threeCheck (level13.getD 4000 ⟨0, []⟩)) = true := by
  decide +kernel

end SymPlGH.Paper.Census
