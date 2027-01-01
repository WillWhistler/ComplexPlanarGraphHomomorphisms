module

public import SymPlGH.Paper.Census.ParityCheck
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open ParityCheck PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem parity11_5 : (fourCheck (level11.getD 5 ⟨0, []⟩) && threeCheck (level11.getD 5 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity11_7 : (fourCheck (level11.getD 7 ⟨0, []⟩) && threeCheck (level11.getD 7 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity11_8 : (fourCheck (level11.getD 8 ⟨0, []⟩) && threeCheck (level11.getD 8 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity11_9 : (fourCheck (level11.getD 9 ⟨0, []⟩) && threeCheck (level11.getD 9 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity11_15 : (fourCheck (level11.getD 15 ⟨0, []⟩) && threeCheck (level11.getD 15 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity11_19 : (fourCheck (level11.getD 19 ⟨0, []⟩) && threeCheck (level11.getD 19 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity11_23 : (fourCheck (level11.getD 23 ⟨0, []⟩) && threeCheck (level11.getD 23 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity11_24 : (fourCheck (level11.getD 24 ⟨0, []⟩) && threeCheck (level11.getD 24 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity11_26 : (fourCheck (level11.getD 26 ⟨0, []⟩) && threeCheck (level11.getD 26 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity11_27 : (fourCheck (level11.getD 27 ⟨0, []⟩) && threeCheck (level11.getD 27 ⟨0, []⟩)) = true := by
  decide +kernel

end SymPlGH.Paper.Census
