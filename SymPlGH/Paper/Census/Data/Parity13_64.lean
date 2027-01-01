module

public import SymPlGH.Paper.Census.ParityCheck
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open ParityCheck PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem parity13_2811 : (fourCheck (level13.getD 2811 ⟨0, []⟩) && threeCheck (level13.getD 2811 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2814 : (fourCheck (level13.getD 2814 ⟨0, []⟩) && threeCheck (level13.getD 2814 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2815 : (fourCheck (level13.getD 2815 ⟨0, []⟩) && threeCheck (level13.getD 2815 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2816 : (fourCheck (level13.getD 2816 ⟨0, []⟩) && threeCheck (level13.getD 2816 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2817 : (fourCheck (level13.getD 2817 ⟨0, []⟩) && threeCheck (level13.getD 2817 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2833 : (fourCheck (level13.getD 2833 ⟨0, []⟩) && threeCheck (level13.getD 2833 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2834 : (fourCheck (level13.getD 2834 ⟨0, []⟩) && threeCheck (level13.getD 2834 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2836 : (fourCheck (level13.getD 2836 ⟨0, []⟩) && threeCheck (level13.getD 2836 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2837 : (fourCheck (level13.getD 2837 ⟨0, []⟩) && threeCheck (level13.getD 2837 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2839 : (fourCheck (level13.getD 2839 ⟨0, []⟩) && threeCheck (level13.getD 2839 ⟨0, []⟩)) = true := by
  decide +kernel

end SymPlGH.Paper.Census
