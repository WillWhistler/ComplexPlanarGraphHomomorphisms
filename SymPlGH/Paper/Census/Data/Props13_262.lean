module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_2620 : (graphEndpointDecision (level13.getD 2620 dflt) && connCheck (level13.getD 2620 dflt) &&
    !graphPlanarDecision (level13.getD 2620 dflt)) = true := by
  decide +kernel

theorem props13_2621 : (graphEndpointDecision (level13.getD 2621 dflt) && connCheck (level13.getD 2621 dflt) &&
    !graphPlanarDecision (level13.getD 2621 dflt)) = true := by
  decide +kernel

theorem props13_2622 : (graphEndpointDecision (level13.getD 2622 dflt) && connCheck (level13.getD 2622 dflt) &&
    !graphPlanarDecision (level13.getD 2622 dflt)) = true := by
  decide +kernel

theorem props13_2623 : (graphEndpointDecision (level13.getD 2623 dflt) && connCheck (level13.getD 2623 dflt) &&
    !graphPlanarDecision (level13.getD 2623 dflt)) = true := by
  decide +kernel

theorem props13_2624 : (graphEndpointDecision (level13.getD 2624 dflt) && connCheck (level13.getD 2624 dflt) &&
    !graphPlanarDecision (level13.getD 2624 dflt)) = true := by
  decide +kernel

theorem props13_2625 : (graphEndpointDecision (level13.getD 2625 dflt) && connCheck (level13.getD 2625 dflt) &&
    !graphPlanarDecision (level13.getD 2625 dflt)) = true := by
  decide +kernel

theorem props13_2626 : (graphEndpointDecision (level13.getD 2626 dflt) && connCheck (level13.getD 2626 dflt) &&
    !graphPlanarDecision (level13.getD 2626 dflt)) = true := by
  decide +kernel

theorem props13_2627 : (graphEndpointDecision (level13.getD 2627 dflt) && connCheck (level13.getD 2627 dflt) &&
    !graphPlanarDecision (level13.getD 2627 dflt)) = true := by
  decide +kernel

theorem props13_2628 : (graphEndpointDecision (level13.getD 2628 dflt) && connCheck (level13.getD 2628 dflt) &&
    !graphPlanarDecision (level13.getD 2628 dflt)) = true := by
  decide +kernel

theorem props13_2629 : (graphEndpointDecision (level13.getD 2629 dflt) && connCheck (level13.getD 2629 dflt) &&
    !graphPlanarDecision (level13.getD 2629 dflt)) = true := by
  decide +kernel

theorem props13_chunk262 : ∀ i ∈ List.range' 2620 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 2620 ∨ i = 2621 ∨ i = 2622 ∨ i = 2623 ∨ i = 2624 ∨ i = 2625 ∨ i = 2626 ∨ i = 2627 ∨ i = 2628 ∨ i = 2629 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_2620, props13_2621, props13_2622, props13_2623, props13_2624, props13_2625, props13_2626, props13_2627, props13_2628, props13_2629]

end SymPlGH.Paper.Census
