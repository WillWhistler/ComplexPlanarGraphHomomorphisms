module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_0 : (graphEndpointDecision (level13.getD 0 dflt) && connCheck (level13.getD 0 dflt) &&
    !graphPlanarDecision (level13.getD 0 dflt)) = true := by
  decide +kernel

theorem props13_1 : (graphEndpointDecision (level13.getD 1 dflt) && connCheck (level13.getD 1 dflt) &&
    !graphPlanarDecision (level13.getD 1 dflt)) = true := by
  decide +kernel

theorem props13_2 : (graphEndpointDecision (level13.getD 2 dflt) && connCheck (level13.getD 2 dflt) &&
    !graphPlanarDecision (level13.getD 2 dflt)) = true := by
  decide +kernel

theorem props13_3 : (graphEndpointDecision (level13.getD 3 dflt) && connCheck (level13.getD 3 dflt) &&
    !graphPlanarDecision (level13.getD 3 dflt)) = true := by
  decide +kernel

theorem props13_4 : (graphEndpointDecision (level13.getD 4 dflt) && connCheck (level13.getD 4 dflt) &&
    !graphPlanarDecision (level13.getD 4 dflt)) = true := by
  decide +kernel

theorem props13_5 : (graphEndpointDecision (level13.getD 5 dflt) && connCheck (level13.getD 5 dflt) &&
    !graphPlanarDecision (level13.getD 5 dflt)) = true := by
  decide +kernel

theorem props13_6 : (graphEndpointDecision (level13.getD 6 dflt) && connCheck (level13.getD 6 dflt) &&
    !graphPlanarDecision (level13.getD 6 dflt)) = true := by
  decide +kernel

theorem props13_7 : (graphEndpointDecision (level13.getD 7 dflt) && connCheck (level13.getD 7 dflt) &&
    !graphPlanarDecision (level13.getD 7 dflt)) = true := by
  decide +kernel

theorem props13_8 : (graphEndpointDecision (level13.getD 8 dflt) && connCheck (level13.getD 8 dflt) &&
    !graphPlanarDecision (level13.getD 8 dflt)) = true := by
  decide +kernel

theorem props13_9 : (graphEndpointDecision (level13.getD 9 dflt) && connCheck (level13.getD 9 dflt) &&
    !graphPlanarDecision (level13.getD 9 dflt)) = true := by
  decide +kernel

theorem props13_chunk0 : ∀ i ∈ List.range' 0 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_0, props13_1, props13_2, props13_3, props13_4, props13_5, props13_6, props13_7, props13_8, props13_9]

end SymPlGH.Paper.Census
