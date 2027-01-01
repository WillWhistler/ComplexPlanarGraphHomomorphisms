module

public import SymPlGH.Paper.Census.ParityCheck
public import SymPlGH.Paper.Census.Data.Levels

@[expose] public section

namespace SymPlGH.Paper.Census

open ParityCheck PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem parity10_0 : (fourCheck (level10.getD 0 ⟨0, []⟩) && threeCheck (level10.getD 0 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity10_1 : (fourCheck (level10.getD 1 ⟨0, []⟩) && threeCheck (level10.getD 1 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity10_2 : (fourCheck (level10.getD 2 ⟨0, []⟩) && threeCheck (level10.getD 2 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity10_3 : (fourCheck (level10.getD 3 ⟨0, []⟩) && threeCheck (level10.getD 3 ⟨0, []⟩)) = true := by
  decide +kernel

end SymPlGH.Paper.Census
