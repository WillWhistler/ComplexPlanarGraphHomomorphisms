module

public import SymPlGH.Paper.Census.ParityCheck
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open ParityCheck PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem parity13_2972 : (fourCheck (level13.getD 2972 ⟨0, []⟩) && threeCheck (level13.getD 2972 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2973 : (fourCheck (level13.getD 2973 ⟨0, []⟩) && threeCheck (level13.getD 2973 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2977 : (fourCheck (level13.getD 2977 ⟨0, []⟩) && threeCheck (level13.getD 2977 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2992 : (fourCheck (level13.getD 2992 ⟨0, []⟩) && threeCheck (level13.getD 2992 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2999 : (fourCheck (level13.getD 2999 ⟨0, []⟩) && threeCheck (level13.getD 2999 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3000 : (fourCheck (level13.getD 3000 ⟨0, []⟩) && threeCheck (level13.getD 3000 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3004 : (fourCheck (level13.getD 3004 ⟨0, []⟩) && threeCheck (level13.getD 3004 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3006 : (fourCheck (level13.getD 3006 ⟨0, []⟩) && threeCheck (level13.getD 3006 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3016 : (fourCheck (level13.getD 3016 ⟨0, []⟩) && threeCheck (level13.getD 3016 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3017 : (fourCheck (level13.getD 3017 ⟨0, []⟩) && threeCheck (level13.getD 3017 ⟨0, []⟩)) = true := by
  decide +kernel

end SymPlGH.Paper.Census
