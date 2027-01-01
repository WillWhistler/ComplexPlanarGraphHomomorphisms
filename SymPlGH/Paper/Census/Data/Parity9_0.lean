module

public import SymPlGH.Paper.Census.ParityCheck
public import SymPlGH.Paper.Census.Data.Levels

@[expose] public section

namespace SymPlGH.Paper.Census

open ParityCheck PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem parity9_0 : (fourCheck (level9.getD 0 ⟨0, []⟩) && threeCheck (level9.getD 0 ⟨0, []⟩)) = true := by
  decide +kernel

end SymPlGH.Paper.Census
