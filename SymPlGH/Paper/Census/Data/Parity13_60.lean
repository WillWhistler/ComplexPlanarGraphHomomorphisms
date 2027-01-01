module

public import SymPlGH.Paper.Census.ParityCheck
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open ParityCheck PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem parity13_2613 : (fourCheck (level13.getD 2613 ⟨0, []⟩) && threeCheck (level13.getD 2613 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2619 : (fourCheck (level13.getD 2619 ⟨0, []⟩) && threeCheck (level13.getD 2619 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2636 : (fourCheck (level13.getD 2636 ⟨0, []⟩) && threeCheck (level13.getD 2636 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2640 : (fourCheck (level13.getD 2640 ⟨0, []⟩) && threeCheck (level13.getD 2640 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2646 : (fourCheck (level13.getD 2646 ⟨0, []⟩) && threeCheck (level13.getD 2646 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2649 : (fourCheck (level13.getD 2649 ⟨0, []⟩) && threeCheck (level13.getD 2649 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2655 : (fourCheck (level13.getD 2655 ⟨0, []⟩) && threeCheck (level13.getD 2655 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2657 : (fourCheck (level13.getD 2657 ⟨0, []⟩) && threeCheck (level13.getD 2657 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2658 : (fourCheck (level13.getD 2658 ⟨0, []⟩) && threeCheck (level13.getD 2658 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2659 : (fourCheck (level13.getD 2659 ⟨0, []⟩) && threeCheck (level13.getD 2659 ⟨0, []⟩)) = true := by
  decide +kernel

end SymPlGH.Paper.Census
