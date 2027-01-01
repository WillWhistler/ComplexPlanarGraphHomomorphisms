module

public import SymPlGH.Paper.Census.ParityCheck
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open ParityCheck PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem parity13_2574 : (fourCheck (level13.getD 2574 ⟨0, []⟩) && threeCheck (level13.getD 2574 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2577 : (fourCheck (level13.getD 2577 ⟨0, []⟩) && threeCheck (level13.getD 2577 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2578 : (fourCheck (level13.getD 2578 ⟨0, []⟩) && threeCheck (level13.getD 2578 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2579 : (fourCheck (level13.getD 2579 ⟨0, []⟩) && threeCheck (level13.getD 2579 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2585 : (fourCheck (level13.getD 2585 ⟨0, []⟩) && threeCheck (level13.getD 2585 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2593 : (fourCheck (level13.getD 2593 ⟨0, []⟩) && threeCheck (level13.getD 2593 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2598 : (fourCheck (level13.getD 2598 ⟨0, []⟩) && threeCheck (level13.getD 2598 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2599 : (fourCheck (level13.getD 2599 ⟨0, []⟩) && threeCheck (level13.getD 2599 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2606 : (fourCheck (level13.getD 2606 ⟨0, []⟩) && threeCheck (level13.getD 2606 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2609 : (fourCheck (level13.getD 2609 ⟨0, []⟩) && threeCheck (level13.getD 2609 ⟨0, []⟩)) = true := by
  decide +kernel

end SymPlGH.Paper.Census
