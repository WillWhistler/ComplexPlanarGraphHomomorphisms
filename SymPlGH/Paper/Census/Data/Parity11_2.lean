module

public import SymPlGH.Paper.Census.ParityCheck
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open ParityCheck PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem parity11_46 : (fourCheck (level11.getD 46 ⟨0, []⟩) && threeCheck (level11.getD 46 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity11_50 : (fourCheck (level11.getD 50 ⟨0, []⟩) && threeCheck (level11.getD 50 ⟨0, []⟩)) = true := by
  decide +kernel

end SymPlGH.Paper.Census
