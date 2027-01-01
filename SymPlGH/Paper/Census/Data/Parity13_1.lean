module

public import SymPlGH.Paper.Census.ParityCheck
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open ParityCheck PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem parity13_22 : (fourCheck (level13.getD 22 ⟨0, []⟩) && threeCheck (level13.getD 22 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_36 : (fourCheck (level13.getD 36 ⟨0, []⟩) && threeCheck (level13.getD 36 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_39 : (fourCheck (level13.getD 39 ⟨0, []⟩) && threeCheck (level13.getD 39 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_40 : (fourCheck (level13.getD 40 ⟨0, []⟩) && threeCheck (level13.getD 40 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_47 : (fourCheck (level13.getD 47 ⟨0, []⟩) && threeCheck (level13.getD 47 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_63 : (fourCheck (level13.getD 63 ⟨0, []⟩) && threeCheck (level13.getD 63 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_71 : (fourCheck (level13.getD 71 ⟨0, []⟩) && threeCheck (level13.getD 71 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_76 : (fourCheck (level13.getD 76 ⟨0, []⟩) && threeCheck (level13.getD 76 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_77 : (fourCheck (level13.getD 77 ⟨0, []⟩) && threeCheck (level13.getD 77 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_78 : (fourCheck (level13.getD 78 ⟨0, []⟩) && threeCheck (level13.getD 78 ⟨0, []⟩)) = true := by
  decide +kernel

end SymPlGH.Paper.Census
