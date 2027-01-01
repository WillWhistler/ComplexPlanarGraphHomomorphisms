module

public import SymPlGH.Paper.Census.ParityCheck
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open ParityCheck PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem parity13_2868 : (fourCheck (level13.getD 2868 ⟨0, []⟩) && threeCheck (level13.getD 2868 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2873 : (fourCheck (level13.getD 2873 ⟨0, []⟩) && threeCheck (level13.getD 2873 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2874 : (fourCheck (level13.getD 2874 ⟨0, []⟩) && threeCheck (level13.getD 2874 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2875 : (fourCheck (level13.getD 2875 ⟨0, []⟩) && threeCheck (level13.getD 2875 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2877 : (fourCheck (level13.getD 2877 ⟨0, []⟩) && threeCheck (level13.getD 2877 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2878 : (fourCheck (level13.getD 2878 ⟨0, []⟩) && threeCheck (level13.getD 2878 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2881 : (fourCheck (level13.getD 2881 ⟨0, []⟩) && threeCheck (level13.getD 2881 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2885 : (fourCheck (level13.getD 2885 ⟨0, []⟩) && threeCheck (level13.getD 2885 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2887 : (fourCheck (level13.getD 2887 ⟨0, []⟩) && threeCheck (level13.getD 2887 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2888 : (fourCheck (level13.getD 2888 ⟨0, []⟩) && threeCheck (level13.getD 2888 ⟨0, []⟩)) = true := by
  decide +kernel

end SymPlGH.Paper.Census
