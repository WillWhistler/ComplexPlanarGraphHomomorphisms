module

public import SymPlGH.Paper.Census.ParityCheck
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open ParityCheck PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem parity13_3867 : (fourCheck (level13.getD 3867 ⟨0, []⟩) && threeCheck (level13.getD 3867 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3868 : (fourCheck (level13.getD 3868 ⟨0, []⟩) && threeCheck (level13.getD 3868 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3870 : (fourCheck (level13.getD 3870 ⟨0, []⟩) && threeCheck (level13.getD 3870 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3871 : (fourCheck (level13.getD 3871 ⟨0, []⟩) && threeCheck (level13.getD 3871 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3872 : (fourCheck (level13.getD 3872 ⟨0, []⟩) && threeCheck (level13.getD 3872 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3873 : (fourCheck (level13.getD 3873 ⟨0, []⟩) && threeCheck (level13.getD 3873 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3887 : (fourCheck (level13.getD 3887 ⟨0, []⟩) && threeCheck (level13.getD 3887 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3894 : (fourCheck (level13.getD 3894 ⟨0, []⟩) && threeCheck (level13.getD 3894 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3896 : (fourCheck (level13.getD 3896 ⟨0, []⟩) && threeCheck (level13.getD 3896 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3897 : (fourCheck (level13.getD 3897 ⟨0, []⟩) && threeCheck (level13.getD 3897 ⟨0, []⟩)) = true := by
  decide +kernel

end SymPlGH.Paper.Census
