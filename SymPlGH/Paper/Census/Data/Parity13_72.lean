module

public import SymPlGH.Paper.Census.ParityCheck
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open ParityCheck PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem parity13_3090 : (fourCheck (level13.getD 3090 ⟨0, []⟩) && threeCheck (level13.getD 3090 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3103 : (fourCheck (level13.getD 3103 ⟨0, []⟩) && threeCheck (level13.getD 3103 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3106 : (fourCheck (level13.getD 3106 ⟨0, []⟩) && threeCheck (level13.getD 3106 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3108 : (fourCheck (level13.getD 3108 ⟨0, []⟩) && threeCheck (level13.getD 3108 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3109 : (fourCheck (level13.getD 3109 ⟨0, []⟩) && threeCheck (level13.getD 3109 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3111 : (fourCheck (level13.getD 3111 ⟨0, []⟩) && threeCheck (level13.getD 3111 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3112 : (fourCheck (level13.getD 3112 ⟨0, []⟩) && threeCheck (level13.getD 3112 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3114 : (fourCheck (level13.getD 3114 ⟨0, []⟩) && threeCheck (level13.getD 3114 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3128 : (fourCheck (level13.getD 3128 ⟨0, []⟩) && threeCheck (level13.getD 3128 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3138 : (fourCheck (level13.getD 3138 ⟨0, []⟩) && threeCheck (level13.getD 3138 ⟨0, []⟩)) = true := by
  decide +kernel

end SymPlGH.Paper.Census
