module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props12_0 : (graphEndpointDecision (level12.getD 0 dflt) && connCheck (level12.getD 0 dflt) &&
    !graphPlanarDecision (level12.getD 0 dflt)) = true := by
  decide +kernel

theorem props12_1 : (graphEndpointDecision (level12.getD 1 dflt) && connCheck (level12.getD 1 dflt) &&
    !graphPlanarDecision (level12.getD 1 dflt)) = true := by
  decide +kernel

theorem props12_2 : (graphEndpointDecision (level12.getD 2 dflt) && connCheck (level12.getD 2 dflt) &&
    !graphPlanarDecision (level12.getD 2 dflt)) = true := by
  decide +kernel

theorem props12_3 : (graphEndpointDecision (level12.getD 3 dflt) && connCheck (level12.getD 3 dflt) &&
    !graphPlanarDecision (level12.getD 3 dflt)) = true := by
  decide +kernel

theorem props12_4 : (graphEndpointDecision (level12.getD 4 dflt) && connCheck (level12.getD 4 dflt) &&
    !graphPlanarDecision (level12.getD 4 dflt)) = true := by
  decide +kernel

theorem props12_5 : (graphEndpointDecision (level12.getD 5 dflt) && connCheck (level12.getD 5 dflt) &&
    !graphPlanarDecision (level12.getD 5 dflt)) = true := by
  decide +kernel

theorem props12_6 : (graphEndpointDecision (level12.getD 6 dflt) && connCheck (level12.getD 6 dflt) &&
    !graphPlanarDecision (level12.getD 6 dflt)) = true := by
  decide +kernel

theorem props12_7 : (graphEndpointDecision (level12.getD 7 dflt) && connCheck (level12.getD 7 dflt) &&
    !graphPlanarDecision (level12.getD 7 dflt)) = true := by
  decide +kernel

theorem props12_8 : (graphEndpointDecision (level12.getD 8 dflt) && connCheck (level12.getD 8 dflt) &&
    !graphPlanarDecision (level12.getD 8 dflt)) = true := by
  decide +kernel

theorem props12_9 : (graphEndpointDecision (level12.getD 9 dflt) && connCheck (level12.getD 9 dflt) &&
    !graphPlanarDecision (level12.getD 9 dflt)) = true := by
  decide +kernel

theorem props12_chunk0 : ∀ i ∈ List.range' 0 10, (graphEndpointDecision (level12.getD i dflt) && connCheck (level12.getD i dflt) &&
    !graphPlanarDecision (level12.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props12_0, props12_1, props12_2, props12_3, props12_4, props12_5, props12_6, props12_7, props12_8, props12_9]

end SymPlGH.Paper.Census
