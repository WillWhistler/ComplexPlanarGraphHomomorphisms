module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_680 : (graphEndpointDecision (level13.getD 680 dflt) && connCheck (level13.getD 680 dflt) &&
    !graphPlanarDecision (level13.getD 680 dflt)) = true := by
  decide +kernel

theorem props13_681 : (graphEndpointDecision (level13.getD 681 dflt) && connCheck (level13.getD 681 dflt) &&
    !graphPlanarDecision (level13.getD 681 dflt)) = true := by
  decide +kernel

theorem props13_682 : (graphEndpointDecision (level13.getD 682 dflt) && connCheck (level13.getD 682 dflt) &&
    !graphPlanarDecision (level13.getD 682 dflt)) = true := by
  decide +kernel

theorem props13_683 : (graphEndpointDecision (level13.getD 683 dflt) && connCheck (level13.getD 683 dflt) &&
    !graphPlanarDecision (level13.getD 683 dflt)) = true := by
  decide +kernel

theorem props13_684 : (graphEndpointDecision (level13.getD 684 dflt) && connCheck (level13.getD 684 dflt) &&
    !graphPlanarDecision (level13.getD 684 dflt)) = true := by
  decide +kernel

theorem props13_685 : (graphEndpointDecision (level13.getD 685 dflt) && connCheck (level13.getD 685 dflt) &&
    !graphPlanarDecision (level13.getD 685 dflt)) = true := by
  decide +kernel

theorem props13_686 : (graphEndpointDecision (level13.getD 686 dflt) && connCheck (level13.getD 686 dflt) &&
    !graphPlanarDecision (level13.getD 686 dflt)) = true := by
  decide +kernel

theorem props13_687 : (graphEndpointDecision (level13.getD 687 dflt) && connCheck (level13.getD 687 dflt) &&
    !graphPlanarDecision (level13.getD 687 dflt)) = true := by
  decide +kernel

theorem props13_688 : (graphEndpointDecision (level13.getD 688 dflt) && connCheck (level13.getD 688 dflt) &&
    !graphPlanarDecision (level13.getD 688 dflt)) = true := by
  decide +kernel

theorem props13_689 : (graphEndpointDecision (level13.getD 689 dflt) && connCheck (level13.getD 689 dflt) &&
    !graphPlanarDecision (level13.getD 689 dflt)) = true := by
  decide +kernel

theorem props13_chunk68 : ∀ i ∈ List.range' 680 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 680 ∨ i = 681 ∨ i = 682 ∨ i = 683 ∨ i = 684 ∨ i = 685 ∨ i = 686 ∨ i = 687 ∨ i = 688 ∨ i = 689 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_680, props13_681, props13_682, props13_683, props13_684, props13_685, props13_686, props13_687, props13_688, props13_689]

end SymPlGH.Paper.Census
