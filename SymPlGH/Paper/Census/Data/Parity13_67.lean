module

public import SymPlGH.Paper.Census.ParityCheck
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open ParityCheck PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem parity13_2892 : (fourCheck (level13.getD 2892 ⟨0, []⟩) && threeCheck (level13.getD 2892 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2894 : (fourCheck (level13.getD 2894 ⟨0, []⟩) && threeCheck (level13.getD 2894 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2899 : (fourCheck (level13.getD 2899 ⟨0, []⟩) && threeCheck (level13.getD 2899 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2908 : (fourCheck (level13.getD 2908 ⟨0, []⟩) && threeCheck (level13.getD 2908 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2921 : (fourCheck (level13.getD 2921 ⟨0, []⟩) && threeCheck (level13.getD 2921 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2927 : (fourCheck (level13.getD 2927 ⟨0, []⟩) && threeCheck (level13.getD 2927 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2929 : (fourCheck (level13.getD 2929 ⟨0, []⟩) && threeCheck (level13.getD 2929 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2940 : (fourCheck (level13.getD 2940 ⟨0, []⟩) && threeCheck (level13.getD 2940 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2941 : (fourCheck (level13.getD 2941 ⟨0, []⟩) && threeCheck (level13.getD 2941 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2942 : (fourCheck (level13.getD 2942 ⟨0, []⟩) && threeCheck (level13.getD 2942 ⟨0, []⟩)) = true := by
  decide +kernel

end SymPlGH.Paper.Census
