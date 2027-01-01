module

public import SymPlGH.Paper.Census.ParityCheck
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open ParityCheck PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem parity13_3611 : (fourCheck (level13.getD 3611 ⟨0, []⟩) && threeCheck (level13.getD 3611 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3612 : (fourCheck (level13.getD 3612 ⟨0, []⟩) && threeCheck (level13.getD 3612 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3617 : (fourCheck (level13.getD 3617 ⟨0, []⟩) && threeCheck (level13.getD 3617 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3628 : (fourCheck (level13.getD 3628 ⟨0, []⟩) && threeCheck (level13.getD 3628 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3635 : (fourCheck (level13.getD 3635 ⟨0, []⟩) && threeCheck (level13.getD 3635 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3638 : (fourCheck (level13.getD 3638 ⟨0, []⟩) && threeCheck (level13.getD 3638 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3641 : (fourCheck (level13.getD 3641 ⟨0, []⟩) && threeCheck (level13.getD 3641 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3642 : (fourCheck (level13.getD 3642 ⟨0, []⟩) && threeCheck (level13.getD 3642 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3643 : (fourCheck (level13.getD 3643 ⟨0, []⟩) && threeCheck (level13.getD 3643 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3645 : (fourCheck (level13.getD 3645 ⟨0, []⟩) && threeCheck (level13.getD 3645 ⟨0, []⟩)) = true := by
  decide +kernel

end SymPlGH.Paper.Census
