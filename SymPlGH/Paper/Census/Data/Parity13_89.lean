module

public import SymPlGH.Paper.Census.ParityCheck
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open ParityCheck PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem parity13_3791 : (fourCheck (level13.getD 3791 ⟨0, []⟩) && threeCheck (level13.getD 3791 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3795 : (fourCheck (level13.getD 3795 ⟨0, []⟩) && threeCheck (level13.getD 3795 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3810 : (fourCheck (level13.getD 3810 ⟨0, []⟩) && threeCheck (level13.getD 3810 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3813 : (fourCheck (level13.getD 3813 ⟨0, []⟩) && threeCheck (level13.getD 3813 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3814 : (fourCheck (level13.getD 3814 ⟨0, []⟩) && threeCheck (level13.getD 3814 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3816 : (fourCheck (level13.getD 3816 ⟨0, []⟩) && threeCheck (level13.getD 3816 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3817 : (fourCheck (level13.getD 3817 ⟨0, []⟩) && threeCheck (level13.getD 3817 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3824 : (fourCheck (level13.getD 3824 ⟨0, []⟩) && threeCheck (level13.getD 3824 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3825 : (fourCheck (level13.getD 3825 ⟨0, []⟩) && threeCheck (level13.getD 3825 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3829 : (fourCheck (level13.getD 3829 ⟨0, []⟩) && threeCheck (level13.getD 3829 ⟨0, []⟩)) = true := by
  decide +kernel

end SymPlGH.Paper.Census
