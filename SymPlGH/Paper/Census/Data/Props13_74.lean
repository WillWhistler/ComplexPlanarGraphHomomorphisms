module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_740 : (graphEndpointDecision (level13.getD 740 dflt) && connCheck (level13.getD 740 dflt) &&
    !graphPlanarDecision (level13.getD 740 dflt)) = true := by
  decide +kernel

theorem props13_741 : (graphEndpointDecision (level13.getD 741 dflt) && connCheck (level13.getD 741 dflt) &&
    !graphPlanarDecision (level13.getD 741 dflt)) = true := by
  decide +kernel

theorem props13_742 : (graphEndpointDecision (level13.getD 742 dflt) && connCheck (level13.getD 742 dflt) &&
    !graphPlanarDecision (level13.getD 742 dflt)) = true := by
  decide +kernel

theorem props13_743 : (graphEndpointDecision (level13.getD 743 dflt) && connCheck (level13.getD 743 dflt) &&
    !graphPlanarDecision (level13.getD 743 dflt)) = true := by
  decide +kernel

theorem props13_744 : (graphEndpointDecision (level13.getD 744 dflt) && connCheck (level13.getD 744 dflt) &&
    !graphPlanarDecision (level13.getD 744 dflt)) = true := by
  decide +kernel

theorem props13_745 : (graphEndpointDecision (level13.getD 745 dflt) && connCheck (level13.getD 745 dflt) &&
    !graphPlanarDecision (level13.getD 745 dflt)) = true := by
  decide +kernel

theorem props13_746 : (graphEndpointDecision (level13.getD 746 dflt) && connCheck (level13.getD 746 dflt) &&
    !graphPlanarDecision (level13.getD 746 dflt)) = true := by
  decide +kernel

theorem props13_747 : (graphEndpointDecision (level13.getD 747 dflt) && connCheck (level13.getD 747 dflt) &&
    !graphPlanarDecision (level13.getD 747 dflt)) = true := by
  decide +kernel

theorem props13_748 : (graphEndpointDecision (level13.getD 748 dflt) && connCheck (level13.getD 748 dflt) &&
    !graphPlanarDecision (level13.getD 748 dflt)) = true := by
  decide +kernel

theorem props13_749 : (graphEndpointDecision (level13.getD 749 dflt) && connCheck (level13.getD 749 dflt) &&
    !graphPlanarDecision (level13.getD 749 dflt)) = true := by
  decide +kernel

theorem props13_chunk74 : ∀ i ∈ List.range' 740 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 740 ∨ i = 741 ∨ i = 742 ∨ i = 743 ∨ i = 744 ∨ i = 745 ∨ i = 746 ∨ i = 747 ∨ i = 748 ∨ i = 749 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_740, props13_741, props13_742, props13_743, props13_744, props13_745, props13_746, props13_747, props13_748, props13_749]

end SymPlGH.Paper.Census
