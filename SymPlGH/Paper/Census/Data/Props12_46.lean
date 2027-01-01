module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props12_460 : (graphEndpointDecision (level12.getD 460 dflt) && connCheck (level12.getD 460 dflt) &&
    !graphPlanarDecision (level12.getD 460 dflt)) = true := by
  decide +kernel

theorem props12_461 : (graphEndpointDecision (level12.getD 461 dflt) && connCheck (level12.getD 461 dflt) &&
    !graphPlanarDecision (level12.getD 461 dflt)) = true := by
  decide +kernel

theorem props12_chunk46 : ∀ i ∈ List.range' 460 2, (graphEndpointDecision (level12.getD i dflt) && connCheck (level12.getD i dflt) &&
    !graphPlanarDecision (level12.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 460 ∨ i = 461 by omega) with rfl | rfl
  exacts [props12_460, props12_461]

end SymPlGH.Paper.Census
