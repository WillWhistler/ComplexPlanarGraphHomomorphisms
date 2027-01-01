module

public import SymPlGH.Paper.Census.ParityCheck
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open ParityCheck PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem parity13_3576 : (fourCheck (level13.getD 3576 ⟨0, []⟩) && threeCheck (level13.getD 3576 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3579 : (fourCheck (level13.getD 3579 ⟨0, []⟩) && threeCheck (level13.getD 3579 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3580 : (fourCheck (level13.getD 3580 ⟨0, []⟩) && threeCheck (level13.getD 3580 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3584 : (fourCheck (level13.getD 3584 ⟨0, []⟩) && threeCheck (level13.getD 3584 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3585 : (fourCheck (level13.getD 3585 ⟨0, []⟩) && threeCheck (level13.getD 3585 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3586 : (fourCheck (level13.getD 3586 ⟨0, []⟩) && threeCheck (level13.getD 3586 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3590 : (fourCheck (level13.getD 3590 ⟨0, []⟩) && threeCheck (level13.getD 3590 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3603 : (fourCheck (level13.getD 3603 ⟨0, []⟩) && threeCheck (level13.getD 3603 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3605 : (fourCheck (level13.getD 3605 ⟨0, []⟩) && threeCheck (level13.getD 3605 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3606 : (fourCheck (level13.getD 3606 ⟨0, []⟩) && threeCheck (level13.getD 3606 ⟨0, []⟩)) = true := by
  decide +kernel

end SymPlGH.Paper.Census
