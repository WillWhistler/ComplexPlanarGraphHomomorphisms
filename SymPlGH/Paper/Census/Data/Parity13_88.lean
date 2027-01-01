module

public import SymPlGH.Paper.Census.ParityCheck
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open ParityCheck PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem parity13_3723 : (fourCheck (level13.getD 3723 ⟨0, []⟩) && threeCheck (level13.getD 3723 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3729 : (fourCheck (level13.getD 3729 ⟨0, []⟩) && threeCheck (level13.getD 3729 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3731 : (fourCheck (level13.getD 3731 ⟨0, []⟩) && threeCheck (level13.getD 3731 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3733 : (fourCheck (level13.getD 3733 ⟨0, []⟩) && threeCheck (level13.getD 3733 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3741 : (fourCheck (level13.getD 3741 ⟨0, []⟩) && threeCheck (level13.getD 3741 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3768 : (fourCheck (level13.getD 3768 ⟨0, []⟩) && threeCheck (level13.getD 3768 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3769 : (fourCheck (level13.getD 3769 ⟨0, []⟩) && threeCheck (level13.getD 3769 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3775 : (fourCheck (level13.getD 3775 ⟨0, []⟩) && threeCheck (level13.getD 3775 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3779 : (fourCheck (level13.getD 3779 ⟨0, []⟩) && threeCheck (level13.getD 3779 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3786 : (fourCheck (level13.getD 3786 ⟨0, []⟩) && threeCheck (level13.getD 3786 ⟨0, []⟩)) = true := by
  decide +kernel

end SymPlGH.Paper.Census
