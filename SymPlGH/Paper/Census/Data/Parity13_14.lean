module

public import SymPlGH.Paper.Census.ParityCheck
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open ParityCheck PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem parity13_565 : (fourCheck (level13.getD 565 ⟨0, []⟩) && threeCheck (level13.getD 565 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_567 : (fourCheck (level13.getD 567 ⟨0, []⟩) && threeCheck (level13.getD 567 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_569 : (fourCheck (level13.getD 569 ⟨0, []⟩) && threeCheck (level13.getD 569 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_570 : (fourCheck (level13.getD 570 ⟨0, []⟩) && threeCheck (level13.getD 570 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_574 : (fourCheck (level13.getD 574 ⟨0, []⟩) && threeCheck (level13.getD 574 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_586 : (fourCheck (level13.getD 586 ⟨0, []⟩) && threeCheck (level13.getD 586 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_593 : (fourCheck (level13.getD 593 ⟨0, []⟩) && threeCheck (level13.getD 593 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_601 : (fourCheck (level13.getD 601 ⟨0, []⟩) && threeCheck (level13.getD 601 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_612 : (fourCheck (level13.getD 612 ⟨0, []⟩) && threeCheck (level13.getD 612 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_624 : (fourCheck (level13.getD 624 ⟨0, []⟩) && threeCheck (level13.getD 624 ⟨0, []⟩)) = true := by
  decide +kernel

end SymPlGH.Paper.Census
