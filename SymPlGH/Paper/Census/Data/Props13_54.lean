module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_540 : (graphEndpointDecision (level13.getD 540 dflt) && connCheck (level13.getD 540 dflt) &&
    !graphPlanarDecision (level13.getD 540 dflt)) = true := by
  decide +kernel

theorem props13_541 : (graphEndpointDecision (level13.getD 541 dflt) && connCheck (level13.getD 541 dflt) &&
    !graphPlanarDecision (level13.getD 541 dflt)) = true := by
  decide +kernel

theorem props13_542 : (graphEndpointDecision (level13.getD 542 dflt) && connCheck (level13.getD 542 dflt) &&
    !graphPlanarDecision (level13.getD 542 dflt)) = true := by
  decide +kernel

theorem props13_543 : (graphEndpointDecision (level13.getD 543 dflt) && connCheck (level13.getD 543 dflt) &&
    !graphPlanarDecision (level13.getD 543 dflt)) = true := by
  decide +kernel

theorem props13_544 : (graphEndpointDecision (level13.getD 544 dflt) && connCheck (level13.getD 544 dflt) &&
    !graphPlanarDecision (level13.getD 544 dflt)) = true := by
  decide +kernel

theorem props13_545 : (graphEndpointDecision (level13.getD 545 dflt) && connCheck (level13.getD 545 dflt) &&
    !graphPlanarDecision (level13.getD 545 dflt)) = true := by
  decide +kernel

theorem props13_546 : (graphEndpointDecision (level13.getD 546 dflt) && connCheck (level13.getD 546 dflt) &&
    !graphPlanarDecision (level13.getD 546 dflt)) = true := by
  decide +kernel

theorem props13_547 : (graphEndpointDecision (level13.getD 547 dflt) && connCheck (level13.getD 547 dflt) &&
    !graphPlanarDecision (level13.getD 547 dflt)) = true := by
  decide +kernel

theorem props13_548 : (graphEndpointDecision (level13.getD 548 dflt) && connCheck (level13.getD 548 dflt) &&
    !graphPlanarDecision (level13.getD 548 dflt)) = true := by
  decide +kernel

theorem props13_549 : (graphEndpointDecision (level13.getD 549 dflt) && connCheck (level13.getD 549 dflt) &&
    !graphPlanarDecision (level13.getD 549 dflt)) = true := by
  decide +kernel

theorem props13_chunk54 : ∀ i ∈ List.range' 540 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 540 ∨ i = 541 ∨ i = 542 ∨ i = 543 ∨ i = 544 ∨ i = 545 ∨ i = 546 ∨ i = 547 ∨ i = 548 ∨ i = 549 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_540, props13_541, props13_542, props13_543, props13_544, props13_545, props13_546, props13_547, props13_548, props13_549]

end SymPlGH.Paper.Census
