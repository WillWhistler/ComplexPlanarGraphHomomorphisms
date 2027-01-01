module

public import SymPlGH.Paper.Census.ParityCheck
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open ParityCheck PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem parity13_628 : (fourCheck (level13.getD 628 ⟨0, []⟩) && threeCheck (level13.getD 628 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_635 : (fourCheck (level13.getD 635 ⟨0, []⟩) && threeCheck (level13.getD 635 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_640 : (fourCheck (level13.getD 640 ⟨0, []⟩) && threeCheck (level13.getD 640 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_642 : (fourCheck (level13.getD 642 ⟨0, []⟩) && threeCheck (level13.getD 642 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_644 : (fourCheck (level13.getD 644 ⟨0, []⟩) && threeCheck (level13.getD 644 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_645 : (fourCheck (level13.getD 645 ⟨0, []⟩) && threeCheck (level13.getD 645 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_647 : (fourCheck (level13.getD 647 ⟨0, []⟩) && threeCheck (level13.getD 647 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_653 : (fourCheck (level13.getD 653 ⟨0, []⟩) && threeCheck (level13.getD 653 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_655 : (fourCheck (level13.getD 655 ⟨0, []⟩) && threeCheck (level13.getD 655 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_662 : (fourCheck (level13.getD 662 ⟨0, []⟩) && threeCheck (level13.getD 662 ⟨0, []⟩)) = true := by
  decide +kernel

end SymPlGH.Paper.Census
