module

public import SymPlGH.Paper.Census.ParityCheck
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open ParityCheck PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem parity13_3019 : (fourCheck (level13.getD 3019 ⟨0, []⟩) && threeCheck (level13.getD 3019 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3021 : (fourCheck (level13.getD 3021 ⟨0, []⟩) && threeCheck (level13.getD 3021 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3031 : (fourCheck (level13.getD 3031 ⟨0, []⟩) && threeCheck (level13.getD 3031 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3032 : (fourCheck (level13.getD 3032 ⟨0, []⟩) && threeCheck (level13.getD 3032 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3033 : (fourCheck (level13.getD 3033 ⟨0, []⟩) && threeCheck (level13.getD 3033 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3044 : (fourCheck (level13.getD 3044 ⟨0, []⟩) && threeCheck (level13.getD 3044 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3046 : (fourCheck (level13.getD 3046 ⟨0, []⟩) && threeCheck (level13.getD 3046 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3050 : (fourCheck (level13.getD 3050 ⟨0, []⟩) && threeCheck (level13.getD 3050 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3054 : (fourCheck (level13.getD 3054 ⟨0, []⟩) && threeCheck (level13.getD 3054 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3055 : (fourCheck (level13.getD 3055 ⟨0, []⟩) && threeCheck (level13.getD 3055 ⟨0, []⟩)) = true := by
  decide +kernel

end SymPlGH.Paper.Census
