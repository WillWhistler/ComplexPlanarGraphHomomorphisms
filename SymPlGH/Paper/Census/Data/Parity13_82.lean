module

public import SymPlGH.Paper.Census.ParityCheck
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open ParityCheck PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem parity13_3482 : (fourCheck (level13.getD 3482 ⟨0, []⟩) && threeCheck (level13.getD 3482 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3485 : (fourCheck (level13.getD 3485 ⟨0, []⟩) && threeCheck (level13.getD 3485 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3486 : (fourCheck (level13.getD 3486 ⟨0, []⟩) && threeCheck (level13.getD 3486 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3488 : (fourCheck (level13.getD 3488 ⟨0, []⟩) && threeCheck (level13.getD 3488 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3493 : (fourCheck (level13.getD 3493 ⟨0, []⟩) && threeCheck (level13.getD 3493 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3501 : (fourCheck (level13.getD 3501 ⟨0, []⟩) && threeCheck (level13.getD 3501 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3507 : (fourCheck (level13.getD 3507 ⟨0, []⟩) && threeCheck (level13.getD 3507 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3513 : (fourCheck (level13.getD 3513 ⟨0, []⟩) && threeCheck (level13.getD 3513 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3516 : (fourCheck (level13.getD 3516 ⟨0, []⟩) && threeCheck (level13.getD 3516 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3523 : (fourCheck (level13.getD 3523 ⟨0, []⟩) && threeCheck (level13.getD 3523 ⟨0, []⟩)) = true := by
  decide +kernel

end SymPlGH.Paper.Census
