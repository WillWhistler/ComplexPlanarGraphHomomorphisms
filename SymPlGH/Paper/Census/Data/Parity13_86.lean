module

public import SymPlGH.Paper.Census.ParityCheck
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open ParityCheck PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem parity13_3649 : (fourCheck (level13.getD 3649 ⟨0, []⟩) && threeCheck (level13.getD 3649 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3650 : (fourCheck (level13.getD 3650 ⟨0, []⟩) && threeCheck (level13.getD 3650 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3652 : (fourCheck (level13.getD 3652 ⟨0, []⟩) && threeCheck (level13.getD 3652 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3654 : (fourCheck (level13.getD 3654 ⟨0, []⟩) && threeCheck (level13.getD 3654 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3655 : (fourCheck (level13.getD 3655 ⟨0, []⟩) && threeCheck (level13.getD 3655 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3659 : (fourCheck (level13.getD 3659 ⟨0, []⟩) && threeCheck (level13.getD 3659 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3662 : (fourCheck (level13.getD 3662 ⟨0, []⟩) && threeCheck (level13.getD 3662 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3664 : (fourCheck (level13.getD 3664 ⟨0, []⟩) && threeCheck (level13.getD 3664 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3675 : (fourCheck (level13.getD 3675 ⟨0, []⟩) && threeCheck (level13.getD 3675 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3677 : (fourCheck (level13.getD 3677 ⟨0, []⟩) && threeCheck (level13.getD 3677 ⟨0, []⟩)) = true := by
  decide +kernel

end SymPlGH.Paper.Census
