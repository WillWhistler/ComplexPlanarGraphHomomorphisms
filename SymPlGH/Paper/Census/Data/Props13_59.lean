module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_590 : (graphEndpointDecision (level13.getD 590 dflt) && connCheck (level13.getD 590 dflt) &&
    !graphPlanarDecision (level13.getD 590 dflt)) = true := by
  decide +kernel

theorem props13_591 : (graphEndpointDecision (level13.getD 591 dflt) && connCheck (level13.getD 591 dflt) &&
    !graphPlanarDecision (level13.getD 591 dflt)) = true := by
  decide +kernel

theorem props13_592 : (graphEndpointDecision (level13.getD 592 dflt) && connCheck (level13.getD 592 dflt) &&
    !graphPlanarDecision (level13.getD 592 dflt)) = true := by
  decide +kernel

theorem props13_593 : (graphEndpointDecision (level13.getD 593 dflt) && connCheck (level13.getD 593 dflt) &&
    !graphPlanarDecision (level13.getD 593 dflt)) = true := by
  decide +kernel

theorem props13_594 : (graphEndpointDecision (level13.getD 594 dflt) && connCheck (level13.getD 594 dflt) &&
    !graphPlanarDecision (level13.getD 594 dflt)) = true := by
  decide +kernel

theorem props13_595 : (graphEndpointDecision (level13.getD 595 dflt) && connCheck (level13.getD 595 dflt) &&
    !graphPlanarDecision (level13.getD 595 dflt)) = true := by
  decide +kernel

theorem props13_596 : (graphEndpointDecision (level13.getD 596 dflt) && connCheck (level13.getD 596 dflt) &&
    !graphPlanarDecision (level13.getD 596 dflt)) = true := by
  decide +kernel

theorem props13_597 : (graphEndpointDecision (level13.getD 597 dflt) && connCheck (level13.getD 597 dflt) &&
    !graphPlanarDecision (level13.getD 597 dflt)) = true := by
  decide +kernel

theorem props13_598 : (graphEndpointDecision (level13.getD 598 dflt) && connCheck (level13.getD 598 dflt) &&
    !graphPlanarDecision (level13.getD 598 dflt)) = true := by
  decide +kernel

theorem props13_599 : (graphEndpointDecision (level13.getD 599 dflt) && connCheck (level13.getD 599 dflt) &&
    !graphPlanarDecision (level13.getD 599 dflt)) = true := by
  decide +kernel

theorem props13_chunk59 : ∀ i ∈ List.range' 590 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 590 ∨ i = 591 ∨ i = 592 ∨ i = 593 ∨ i = 594 ∨ i = 595 ∨ i = 596 ∨ i = 597 ∨ i = 598 ∨ i = 599 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_590, props13_591, props13_592, props13_593, props13_594, props13_595, props13_596, props13_597, props13_598, props13_599]

end SymPlGH.Paper.Census
