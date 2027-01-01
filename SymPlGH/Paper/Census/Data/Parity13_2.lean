module

public import SymPlGH.Paper.Census.ParityCheck
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open ParityCheck PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem parity13_85 : (fourCheck (level13.getD 85 ⟨0, []⟩) && threeCheck (level13.getD 85 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_102 : (fourCheck (level13.getD 102 ⟨0, []⟩) && threeCheck (level13.getD 102 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_107 : (fourCheck (level13.getD 107 ⟨0, []⟩) && threeCheck (level13.getD 107 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_110 : (fourCheck (level13.getD 110 ⟨0, []⟩) && threeCheck (level13.getD 110 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_114 : (fourCheck (level13.getD 114 ⟨0, []⟩) && threeCheck (level13.getD 114 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_115 : (fourCheck (level13.getD 115 ⟨0, []⟩) && threeCheck (level13.getD 115 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_117 : (fourCheck (level13.getD 117 ⟨0, []⟩) && threeCheck (level13.getD 117 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_123 : (fourCheck (level13.getD 123 ⟨0, []⟩) && threeCheck (level13.getD 123 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_124 : (fourCheck (level13.getD 124 ⟨0, []⟩) && threeCheck (level13.getD 124 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_125 : (fourCheck (level13.getD 125 ⟨0, []⟩) && threeCheck (level13.getD 125 ⟨0, []⟩)) = true := by
  decide +kernel

end SymPlGH.Paper.Census
