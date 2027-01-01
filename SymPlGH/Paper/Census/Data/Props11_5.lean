module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props11_50 : (graphEndpointDecision (level11.getD 50 dflt) && connCheck (level11.getD 50 dflt) &&
    !graphPlanarDecision (level11.getD 50 dflt)) = true := by
  decide +kernel

theorem props11_chunk5 : ∀ i ∈ List.range' 50 1, (graphEndpointDecision (level11.getD i dflt) && connCheck (level11.getD i dflt) &&
    !graphPlanarDecision (level11.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 50 by omega) with rfl
  exacts [props11_50]

end SymPlGH.Paper.Census
