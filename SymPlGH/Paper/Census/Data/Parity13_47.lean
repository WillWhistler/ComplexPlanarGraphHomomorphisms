module

public import SymPlGH.Paper.Census.ParityCheck
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open ParityCheck PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem parity13_2069 : (fourCheck (level13.getD 2069 ⟨0, []⟩) && threeCheck (level13.getD 2069 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2071 : (fourCheck (level13.getD 2071 ⟨0, []⟩) && threeCheck (level13.getD 2071 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2072 : (fourCheck (level13.getD 2072 ⟨0, []⟩) && threeCheck (level13.getD 2072 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2073 : (fourCheck (level13.getD 2073 ⟨0, []⟩) && threeCheck (level13.getD 2073 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2079 : (fourCheck (level13.getD 2079 ⟨0, []⟩) && threeCheck (level13.getD 2079 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2081 : (fourCheck (level13.getD 2081 ⟨0, []⟩) && threeCheck (level13.getD 2081 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2082 : (fourCheck (level13.getD 2082 ⟨0, []⟩) && threeCheck (level13.getD 2082 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2084 : (fourCheck (level13.getD 2084 ⟨0, []⟩) && threeCheck (level13.getD 2084 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2085 : (fourCheck (level13.getD 2085 ⟨0, []⟩) && threeCheck (level13.getD 2085 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2086 : (fourCheck (level13.getD 2086 ⟨0, []⟩) && threeCheck (level13.getD 2086 ⟨0, []⟩)) = true := by
  decide +kernel

end SymPlGH.Paper.Census
