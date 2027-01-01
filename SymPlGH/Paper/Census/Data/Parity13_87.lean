module

public import SymPlGH.Paper.Census.ParityCheck
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open ParityCheck PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem parity13_3678 : (fourCheck (level13.getD 3678 ⟨0, []⟩) && threeCheck (level13.getD 3678 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3682 : (fourCheck (level13.getD 3682 ⟨0, []⟩) && threeCheck (level13.getD 3682 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3685 : (fourCheck (level13.getD 3685 ⟨0, []⟩) && threeCheck (level13.getD 3685 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3689 : (fourCheck (level13.getD 3689 ⟨0, []⟩) && threeCheck (level13.getD 3689 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3690 : (fourCheck (level13.getD 3690 ⟨0, []⟩) && threeCheck (level13.getD 3690 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3698 : (fourCheck (level13.getD 3698 ⟨0, []⟩) && threeCheck (level13.getD 3698 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3703 : (fourCheck (level13.getD 3703 ⟨0, []⟩) && threeCheck (level13.getD 3703 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3706 : (fourCheck (level13.getD 3706 ⟨0, []⟩) && threeCheck (level13.getD 3706 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3708 : (fourCheck (level13.getD 3708 ⟨0, []⟩) && threeCheck (level13.getD 3708 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3716 : (fourCheck (level13.getD 3716 ⟨0, []⟩) && threeCheck (level13.getD 3716 ⟨0, []⟩)) = true := by
  decide +kernel

end SymPlGH.Paper.Census
