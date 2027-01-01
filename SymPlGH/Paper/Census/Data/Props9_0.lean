module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props9_0 : (graphEndpointDecision (level9.getD 0 dflt) && connCheck (level9.getD 0 dflt) &&
    !graphPlanarDecision (level9.getD 0 dflt)) = true := by
  decide +kernel

theorem props9_chunk0 : ∀ i ∈ List.range' 0 1, (graphEndpointDecision (level9.getD i dflt) && connCheck (level9.getD i dflt) &&
    !graphPlanarDecision (level9.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 0 by omega) with rfl
  exacts [props9_0]

end SymPlGH.Paper.Census
