module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_650 : (graphEndpointDecision (level13.getD 650 dflt) && connCheck (level13.getD 650 dflt) &&
    !graphPlanarDecision (level13.getD 650 dflt)) = true := by
  decide +kernel

theorem props13_651 : (graphEndpointDecision (level13.getD 651 dflt) && connCheck (level13.getD 651 dflt) &&
    !graphPlanarDecision (level13.getD 651 dflt)) = true := by
  decide +kernel

theorem props13_652 : (graphEndpointDecision (level13.getD 652 dflt) && connCheck (level13.getD 652 dflt) &&
    !graphPlanarDecision (level13.getD 652 dflt)) = true := by
  decide +kernel

theorem props13_653 : (graphEndpointDecision (level13.getD 653 dflt) && connCheck (level13.getD 653 dflt) &&
    !graphPlanarDecision (level13.getD 653 dflt)) = true := by
  decide +kernel

theorem props13_654 : (graphEndpointDecision (level13.getD 654 dflt) && connCheck (level13.getD 654 dflt) &&
    !graphPlanarDecision (level13.getD 654 dflt)) = true := by
  decide +kernel

theorem props13_655 : (graphEndpointDecision (level13.getD 655 dflt) && connCheck (level13.getD 655 dflt) &&
    !graphPlanarDecision (level13.getD 655 dflt)) = true := by
  decide +kernel

theorem props13_656 : (graphEndpointDecision (level13.getD 656 dflt) && connCheck (level13.getD 656 dflt) &&
    !graphPlanarDecision (level13.getD 656 dflt)) = true := by
  decide +kernel

theorem props13_657 : (graphEndpointDecision (level13.getD 657 dflt) && connCheck (level13.getD 657 dflt) &&
    !graphPlanarDecision (level13.getD 657 dflt)) = true := by
  decide +kernel

theorem props13_658 : (graphEndpointDecision (level13.getD 658 dflt) && connCheck (level13.getD 658 dflt) &&
    !graphPlanarDecision (level13.getD 658 dflt)) = true := by
  decide +kernel

theorem props13_659 : (graphEndpointDecision (level13.getD 659 dflt) && connCheck (level13.getD 659 dflt) &&
    !graphPlanarDecision (level13.getD 659 dflt)) = true := by
  decide +kernel

theorem props13_chunk65 : ∀ i ∈ List.range' 650 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 650 ∨ i = 651 ∨ i = 652 ∨ i = 653 ∨ i = 654 ∨ i = 655 ∨ i = 656 ∨ i = 657 ∨ i = 658 ∨ i = 659 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_650, props13_651, props13_652, props13_653, props13_654, props13_655, props13_656, props13_657, props13_658, props13_659]

end SymPlGH.Paper.Census
