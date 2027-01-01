module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_560 : (graphEndpointDecision (level13.getD 560 dflt) && connCheck (level13.getD 560 dflt) &&
    !graphPlanarDecision (level13.getD 560 dflt)) = true := by
  decide +kernel

theorem props13_561 : (graphEndpointDecision (level13.getD 561 dflt) && connCheck (level13.getD 561 dflt) &&
    !graphPlanarDecision (level13.getD 561 dflt)) = true := by
  decide +kernel

theorem props13_562 : (graphEndpointDecision (level13.getD 562 dflt) && connCheck (level13.getD 562 dflt) &&
    !graphPlanarDecision (level13.getD 562 dflt)) = true := by
  decide +kernel

theorem props13_563 : (graphEndpointDecision (level13.getD 563 dflt) && connCheck (level13.getD 563 dflt) &&
    !graphPlanarDecision (level13.getD 563 dflt)) = true := by
  decide +kernel

theorem props13_564 : (graphEndpointDecision (level13.getD 564 dflt) && connCheck (level13.getD 564 dflt) &&
    !graphPlanarDecision (level13.getD 564 dflt)) = true := by
  decide +kernel

theorem props13_565 : (graphEndpointDecision (level13.getD 565 dflt) && connCheck (level13.getD 565 dflt) &&
    !graphPlanarDecision (level13.getD 565 dflt)) = true := by
  decide +kernel

theorem props13_566 : (graphEndpointDecision (level13.getD 566 dflt) && connCheck (level13.getD 566 dflt) &&
    !graphPlanarDecision (level13.getD 566 dflt)) = true := by
  decide +kernel

theorem props13_567 : (graphEndpointDecision (level13.getD 567 dflt) && connCheck (level13.getD 567 dflt) &&
    !graphPlanarDecision (level13.getD 567 dflt)) = true := by
  decide +kernel

theorem props13_568 : (graphEndpointDecision (level13.getD 568 dflt) && connCheck (level13.getD 568 dflt) &&
    !graphPlanarDecision (level13.getD 568 dflt)) = true := by
  decide +kernel

theorem props13_569 : (graphEndpointDecision (level13.getD 569 dflt) && connCheck (level13.getD 569 dflt) &&
    !graphPlanarDecision (level13.getD 569 dflt)) = true := by
  decide +kernel

theorem props13_chunk56 : ∀ i ∈ List.range' 560 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 560 ∨ i = 561 ∨ i = 562 ∨ i = 563 ∨ i = 564 ∨ i = 565 ∨ i = 566 ∨ i = 567 ∨ i = 568 ∨ i = 569 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_560, props13_561, props13_562, props13_563, props13_564, props13_565, props13_566, props13_567, props13_568, props13_569]

end SymPlGH.Paper.Census
