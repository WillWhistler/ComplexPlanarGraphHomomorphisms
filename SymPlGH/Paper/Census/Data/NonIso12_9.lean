module

public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem nonIso12_9 : adjacentFrom level12 450 11 = true := by
  decide +kernel

end SymPlGH.Paper.Census
