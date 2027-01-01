module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_2540 : (graphEndpointDecision (level13.getD 2540 dflt) && connCheck (level13.getD 2540 dflt) &&
    !graphPlanarDecision (level13.getD 2540 dflt)) = true := by
  decide +kernel

theorem props13_2541 : (graphEndpointDecision (level13.getD 2541 dflt) && connCheck (level13.getD 2541 dflt) &&
    !graphPlanarDecision (level13.getD 2541 dflt)) = true := by
  decide +kernel

theorem props13_2542 : (graphEndpointDecision (level13.getD 2542 dflt) && connCheck (level13.getD 2542 dflt) &&
    !graphPlanarDecision (level13.getD 2542 dflt)) = true := by
  decide +kernel

theorem props13_2543 : (graphEndpointDecision (level13.getD 2543 dflt) && connCheck (level13.getD 2543 dflt) &&
    !graphPlanarDecision (level13.getD 2543 dflt)) = true := by
  decide +kernel

theorem props13_2544 : (graphEndpointDecision (level13.getD 2544 dflt) && connCheck (level13.getD 2544 dflt) &&
    !graphPlanarDecision (level13.getD 2544 dflt)) = true := by
  decide +kernel

theorem props13_2545 : (graphEndpointDecision (level13.getD 2545 dflt) && connCheck (level13.getD 2545 dflt) &&
    !graphPlanarDecision (level13.getD 2545 dflt)) = true := by
  decide +kernel

theorem props13_2546 : (graphEndpointDecision (level13.getD 2546 dflt) && connCheck (level13.getD 2546 dflt) &&
    !graphPlanarDecision (level13.getD 2546 dflt)) = true := by
  decide +kernel

theorem props13_2547 : (graphEndpointDecision (level13.getD 2547 dflt) && connCheck (level13.getD 2547 dflt) &&
    !graphPlanarDecision (level13.getD 2547 dflt)) = true := by
  decide +kernel

theorem props13_2548 : (graphEndpointDecision (level13.getD 2548 dflt) && connCheck (level13.getD 2548 dflt) &&
    !graphPlanarDecision (level13.getD 2548 dflt)) = true := by
  decide +kernel

theorem props13_2549 : (graphEndpointDecision (level13.getD 2549 dflt) && connCheck (level13.getD 2549 dflt) &&
    !graphPlanarDecision (level13.getD 2549 dflt)) = true := by
  decide +kernel

theorem props13_chunk254 : ∀ i ∈ List.range' 2540 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 2540 ∨ i = 2541 ∨ i = 2542 ∨ i = 2543 ∨ i = 2544 ∨ i = 2545 ∨ i = 2546 ∨ i = 2547 ∨ i = 2548 ∨ i = 2549 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_2540, props13_2541, props13_2542, props13_2543, props13_2544, props13_2545, props13_2546, props13_2547, props13_2548, props13_2549]

end SymPlGH.Paper.Census
