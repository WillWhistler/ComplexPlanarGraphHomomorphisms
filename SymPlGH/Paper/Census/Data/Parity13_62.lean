module

public import SymPlGH.Paper.Census.ParityCheck
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open ParityCheck PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem parity13_2719 : (fourCheck (level13.getD 2719 ⟨0, []⟩) && threeCheck (level13.getD 2719 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2724 : (fourCheck (level13.getD 2724 ⟨0, []⟩) && threeCheck (level13.getD 2724 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2726 : (fourCheck (level13.getD 2726 ⟨0, []⟩) && threeCheck (level13.getD 2726 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2728 : (fourCheck (level13.getD 2728 ⟨0, []⟩) && threeCheck (level13.getD 2728 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2732 : (fourCheck (level13.getD 2732 ⟨0, []⟩) && threeCheck (level13.getD 2732 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2733 : (fourCheck (level13.getD 2733 ⟨0, []⟩) && threeCheck (level13.getD 2733 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2741 : (fourCheck (level13.getD 2741 ⟨0, []⟩) && threeCheck (level13.getD 2741 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2752 : (fourCheck (level13.getD 2752 ⟨0, []⟩) && threeCheck (level13.getD 2752 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2753 : (fourCheck (level13.getD 2753 ⟨0, []⟩) && threeCheck (level13.getD 2753 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2758 : (fourCheck (level13.getD 2758 ⟨0, []⟩) && threeCheck (level13.getD 2758 ⟨0, []⟩)) = true := by
  decide +kernel

end SymPlGH.Paper.Census
