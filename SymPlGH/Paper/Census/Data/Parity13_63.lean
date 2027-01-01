module

public import SymPlGH.Paper.Census.ParityCheck
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open ParityCheck PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem parity13_2764 : (fourCheck (level13.getD 2764 ⟨0, []⟩) && threeCheck (level13.getD 2764 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2773 : (fourCheck (level13.getD 2773 ⟨0, []⟩) && threeCheck (level13.getD 2773 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2776 : (fourCheck (level13.getD 2776 ⟨0, []⟩) && threeCheck (level13.getD 2776 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2779 : (fourCheck (level13.getD 2779 ⟨0, []⟩) && threeCheck (level13.getD 2779 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2783 : (fourCheck (level13.getD 2783 ⟨0, []⟩) && threeCheck (level13.getD 2783 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2790 : (fourCheck (level13.getD 2790 ⟨0, []⟩) && threeCheck (level13.getD 2790 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2792 : (fourCheck (level13.getD 2792 ⟨0, []⟩) && threeCheck (level13.getD 2792 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2802 : (fourCheck (level13.getD 2802 ⟨0, []⟩) && threeCheck (level13.getD 2802 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2808 : (fourCheck (level13.getD 2808 ⟨0, []⟩) && threeCheck (level13.getD 2808 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2809 : (fourCheck (level13.getD 2809 ⟨0, []⟩) && threeCheck (level13.getD 2809 ⟨0, []⟩)) = true := by
  decide +kernel

end SymPlGH.Paper.Census
