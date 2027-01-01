module

public import SymPlGH.Paper.Census.ParityCheck
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open ParityCheck PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem parity13_2662 : (fourCheck (level13.getD 2662 ⟨0, []⟩) && threeCheck (level13.getD 2662 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2667 : (fourCheck (level13.getD 2667 ⟨0, []⟩) && threeCheck (level13.getD 2667 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2670 : (fourCheck (level13.getD 2670 ⟨0, []⟩) && threeCheck (level13.getD 2670 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2675 : (fourCheck (level13.getD 2675 ⟨0, []⟩) && threeCheck (level13.getD 2675 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2676 : (fourCheck (level13.getD 2676 ⟨0, []⟩) && threeCheck (level13.getD 2676 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2677 : (fourCheck (level13.getD 2677 ⟨0, []⟩) && threeCheck (level13.getD 2677 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2695 : (fourCheck (level13.getD 2695 ⟨0, []⟩) && threeCheck (level13.getD 2695 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2697 : (fourCheck (level13.getD 2697 ⟨0, []⟩) && threeCheck (level13.getD 2697 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2711 : (fourCheck (level13.getD 2711 ⟨0, []⟩) && threeCheck (level13.getD 2711 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2718 : (fourCheck (level13.getD 2718 ⟨0, []⟩) && threeCheck (level13.getD 2718 ⟨0, []⟩)) = true := by
  decide +kernel

end SymPlGH.Paper.Census
