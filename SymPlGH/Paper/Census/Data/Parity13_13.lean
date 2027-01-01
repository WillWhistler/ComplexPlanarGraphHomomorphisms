module

public import SymPlGH.Paper.Census.ParityCheck
public import SymPlGH.Paper.Census.Data.ParityBig13_561
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open ParityCheck PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem parity13_522 : (fourCheck (level13.getD 522 ⟨0, []⟩) && threeCheck (level13.getD 522 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_526 : (fourCheck (level13.getD 526 ⟨0, []⟩) && threeCheck (level13.getD 526 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_529 : (fourCheck (level13.getD 529 ⟨0, []⟩) && threeCheck (level13.getD 529 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_533 : (fourCheck (level13.getD 533 ⟨0, []⟩) && threeCheck (level13.getD 533 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_536 : (fourCheck (level13.getD 536 ⟨0, []⟩) && threeCheck (level13.getD 536 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_537 : (fourCheck (level13.getD 537 ⟨0, []⟩) && threeCheck (level13.getD 537 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_546 : (fourCheck (level13.getD 546 ⟨0, []⟩) && threeCheck (level13.getD 546 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_555 : (fourCheck (level13.getD 555 ⟨0, []⟩) && threeCheck (level13.getD 555 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_558 : (fourCheck (level13.getD 558 ⟨0, []⟩) && threeCheck (level13.getD 558 ⟨0, []⟩)) = true := by
  decide +kernel

end SymPlGH.Paper.Census
