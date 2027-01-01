module

public import SymPlGH.Paper.Census.ParityCheck
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open ParityCheck PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem parity13_1967 : (fourCheck (level13.getD 1967 ⟨0, []⟩) && threeCheck (level13.getD 1967 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1971 : (fourCheck (level13.getD 1971 ⟨0, []⟩) && threeCheck (level13.getD 1971 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1981 : (fourCheck (level13.getD 1981 ⟨0, []⟩) && threeCheck (level13.getD 1981 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1988 : (fourCheck (level13.getD 1988 ⟨0, []⟩) && threeCheck (level13.getD 1988 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1996 : (fourCheck (level13.getD 1996 ⟨0, []⟩) && threeCheck (level13.getD 1996 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2001 : (fourCheck (level13.getD 2001 ⟨0, []⟩) && threeCheck (level13.getD 2001 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2003 : (fourCheck (level13.getD 2003 ⟨0, []⟩) && threeCheck (level13.getD 2003 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2004 : (fourCheck (level13.getD 2004 ⟨0, []⟩) && threeCheck (level13.getD 2004 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2006 : (fourCheck (level13.getD 2006 ⟨0, []⟩) && threeCheck (level13.getD 2006 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2012 : (fourCheck (level13.getD 2012 ⟨0, []⟩) && threeCheck (level13.getD 2012 ⟨0, []⟩)) = true := by
  decide +kernel

end SymPlGH.Paper.Census
