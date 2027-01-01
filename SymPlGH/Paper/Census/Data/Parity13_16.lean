module

public import SymPlGH.Paper.Census.ParityCheck
public import SymPlGH.Paper.Census.Data.ParityBig13_674
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open ParityCheck PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem parity13_697 : (fourCheck (level13.getD 697 ⟨0, []⟩) && threeCheck (level13.getD 697 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_705 : (fourCheck (level13.getD 705 ⟨0, []⟩) && threeCheck (level13.getD 705 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_708 : (fourCheck (level13.getD 708 ⟨0, []⟩) && threeCheck (level13.getD 708 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_709 : (fourCheck (level13.getD 709 ⟨0, []⟩) && threeCheck (level13.getD 709 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_716 : (fourCheck (level13.getD 716 ⟨0, []⟩) && threeCheck (level13.getD 716 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_717 : (fourCheck (level13.getD 717 ⟨0, []⟩) && threeCheck (level13.getD 717 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_722 : (fourCheck (level13.getD 722 ⟨0, []⟩) && threeCheck (level13.getD 722 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_723 : (fourCheck (level13.getD 723 ⟨0, []⟩) && threeCheck (level13.getD 723 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_729 : (fourCheck (level13.getD 729 ⟨0, []⟩) && threeCheck (level13.getD 729 ⟨0, []⟩)) = true := by
  decide +kernel

end SymPlGH.Paper.Census
