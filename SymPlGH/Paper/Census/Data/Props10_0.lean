module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props10_0 : (graphEndpointDecision (level10.getD 0 dflt) && connCheck (level10.getD 0 dflt) &&
    !graphPlanarDecision (level10.getD 0 dflt)) = true := by
  decide +kernel

theorem props10_1 : (graphEndpointDecision (level10.getD 1 dflt) && connCheck (level10.getD 1 dflt) &&
    !graphPlanarDecision (level10.getD 1 dflt)) = true := by
  decide +kernel

theorem props10_2 : (graphEndpointDecision (level10.getD 2 dflt) && connCheck (level10.getD 2 dflt) &&
    !graphPlanarDecision (level10.getD 2 dflt)) = true := by
  decide +kernel

theorem props10_3 : (graphEndpointDecision (level10.getD 3 dflt) && connCheck (level10.getD 3 dflt) &&
    !graphPlanarDecision (level10.getD 3 dflt)) = true := by
  decide +kernel

theorem props10_4 : (graphEndpointDecision (level10.getD 4 dflt) && connCheck (level10.getD 4 dflt) &&
    !graphPlanarDecision (level10.getD 4 dflt)) = true := by
  decide +kernel

theorem props10_5 : (graphEndpointDecision (level10.getD 5 dflt) && connCheck (level10.getD 5 dflt) &&
    !graphPlanarDecision (level10.getD 5 dflt)) = true := by
  decide +kernel

theorem props10_chunk0 : ∀ i ∈ List.range' 0 6, (graphEndpointDecision (level10.getD i dflt) && connCheck (level10.getD i dflt) &&
    !graphPlanarDecision (level10.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 by omega) with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props10_0, props10_1, props10_2, props10_3, props10_4, props10_5]

end SymPlGH.Paper.Census
