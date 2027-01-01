module

public import SymPlGH.Paper.Census.ParityCheck
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open ParityCheck PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem parity13_3060 : (fourCheck (level13.getD 3060 ⟨0, []⟩) && threeCheck (level13.getD 3060 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3064 : (fourCheck (level13.getD 3064 ⟨0, []⟩) && threeCheck (level13.getD 3064 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3068 : (fourCheck (level13.getD 3068 ⟨0, []⟩) && threeCheck (level13.getD 3068 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3072 : (fourCheck (level13.getD 3072 ⟨0, []⟩) && threeCheck (level13.getD 3072 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3075 : (fourCheck (level13.getD 3075 ⟨0, []⟩) && threeCheck (level13.getD 3075 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3076 : (fourCheck (level13.getD 3076 ⟨0, []⟩) && threeCheck (level13.getD 3076 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3078 : (fourCheck (level13.getD 3078 ⟨0, []⟩) && threeCheck (level13.getD 3078 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3079 : (fourCheck (level13.getD 3079 ⟨0, []⟩) && threeCheck (level13.getD 3079 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3080 : (fourCheck (level13.getD 3080 ⟨0, []⟩) && threeCheck (level13.getD 3080 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3082 : (fourCheck (level13.getD 3082 ⟨0, []⟩) && threeCheck (level13.getD 3082 ⟨0, []⟩)) = true := by
  decide +kernel

end SymPlGH.Paper.Census
