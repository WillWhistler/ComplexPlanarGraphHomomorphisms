module

public import SymPlGH.Paper.Census.ParityCheck
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open ParityCheck PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem parity13_2840 : (fourCheck (level13.getD 2840 ⟨0, []⟩) && threeCheck (level13.getD 2840 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2843 : (fourCheck (level13.getD 2843 ⟨0, []⟩) && threeCheck (level13.getD 2843 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2847 : (fourCheck (level13.getD 2847 ⟨0, []⟩) && threeCheck (level13.getD 2847 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2849 : (fourCheck (level13.getD 2849 ⟨0, []⟩) && threeCheck (level13.getD 2849 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2850 : (fourCheck (level13.getD 2850 ⟨0, []⟩) && threeCheck (level13.getD 2850 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2853 : (fourCheck (level13.getD 2853 ⟨0, []⟩) && threeCheck (level13.getD 2853 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2854 : (fourCheck (level13.getD 2854 ⟨0, []⟩) && threeCheck (level13.getD 2854 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2864 : (fourCheck (level13.getD 2864 ⟨0, []⟩) && threeCheck (level13.getD 2864 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2865 : (fourCheck (level13.getD 2865 ⟨0, []⟩) && threeCheck (level13.getD 2865 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2866 : (fourCheck (level13.getD 2866 ⟨0, []⟩) && threeCheck (level13.getD 2866 ⟨0, []⟩)) = true := by
  decide +kernel

end SymPlGH.Paper.Census
