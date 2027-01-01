module

public import SymPlGH.Paper.Census.ParityCheck
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open ParityCheck PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem parity11_29 : (fourCheck (level11.getD 29 ⟨0, []⟩) && threeCheck (level11.getD 29 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity11_30 : (fourCheck (level11.getD 30 ⟨0, []⟩) && threeCheck (level11.getD 30 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity11_31 : (fourCheck (level11.getD 31 ⟨0, []⟩) && threeCheck (level11.getD 31 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity11_32 : (fourCheck (level11.getD 32 ⟨0, []⟩) && threeCheck (level11.getD 32 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity11_35 : (fourCheck (level11.getD 35 ⟨0, []⟩) && threeCheck (level11.getD 35 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity11_36 : (fourCheck (level11.getD 36 ⟨0, []⟩) && threeCheck (level11.getD 36 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity11_39 : (fourCheck (level11.getD 39 ⟨0, []⟩) && threeCheck (level11.getD 39 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity11_40 : (fourCheck (level11.getD 40 ⟨0, []⟩) && threeCheck (level11.getD 40 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity11_42 : (fourCheck (level11.getD 42 ⟨0, []⟩) && threeCheck (level11.getD 42 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity11_43 : (fourCheck (level11.getD 43 ⟨0, []⟩) && threeCheck (level11.getD 43 ⟨0, []⟩)) = true := by
  decide +kernel

end SymPlGH.Paper.Census
