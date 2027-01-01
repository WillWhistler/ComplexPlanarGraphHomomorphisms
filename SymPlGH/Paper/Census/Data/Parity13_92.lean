module

public import SymPlGH.Paper.Census.ParityCheck
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open ParityCheck PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem parity13_3900 : (fourCheck (level13.getD 3900 ⟨0, []⟩) && threeCheck (level13.getD 3900 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3901 : (fourCheck (level13.getD 3901 ⟨0, []⟩) && threeCheck (level13.getD 3901 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3904 : (fourCheck (level13.getD 3904 ⟨0, []⟩) && threeCheck (level13.getD 3904 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3905 : (fourCheck (level13.getD 3905 ⟨0, []⟩) && threeCheck (level13.getD 3905 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3907 : (fourCheck (level13.getD 3907 ⟨0, []⟩) && threeCheck (level13.getD 3907 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3910 : (fourCheck (level13.getD 3910 ⟨0, []⟩) && threeCheck (level13.getD 3910 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3911 : (fourCheck (level13.getD 3911 ⟨0, []⟩) && threeCheck (level13.getD 3911 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3918 : (fourCheck (level13.getD 3918 ⟨0, []⟩) && threeCheck (level13.getD 3918 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3919 : (fourCheck (level13.getD 3919 ⟨0, []⟩) && threeCheck (level13.getD 3919 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3921 : (fourCheck (level13.getD 3921 ⟨0, []⟩) && threeCheck (level13.getD 3921 ⟨0, []⟩)) = true := by
  decide +kernel

end SymPlGH.Paper.Census
