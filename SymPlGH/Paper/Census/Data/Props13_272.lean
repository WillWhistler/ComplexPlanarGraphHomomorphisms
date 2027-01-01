module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_2720 : (graphEndpointDecision (level13.getD 2720 dflt) && connCheck (level13.getD 2720 dflt) &&
    !graphPlanarDecision (level13.getD 2720 dflt)) = true := by
  decide +kernel

theorem props13_2721 : (graphEndpointDecision (level13.getD 2721 dflt) && connCheck (level13.getD 2721 dflt) &&
    !graphPlanarDecision (level13.getD 2721 dflt)) = true := by
  decide +kernel

theorem props13_2722 : (graphEndpointDecision (level13.getD 2722 dflt) && connCheck (level13.getD 2722 dflt) &&
    !graphPlanarDecision (level13.getD 2722 dflt)) = true := by
  decide +kernel

theorem props13_2723 : (graphEndpointDecision (level13.getD 2723 dflt) && connCheck (level13.getD 2723 dflt) &&
    !graphPlanarDecision (level13.getD 2723 dflt)) = true := by
  decide +kernel

theorem props13_2724 : (graphEndpointDecision (level13.getD 2724 dflt) && connCheck (level13.getD 2724 dflt) &&
    !graphPlanarDecision (level13.getD 2724 dflt)) = true := by
  decide +kernel

theorem props13_2725 : (graphEndpointDecision (level13.getD 2725 dflt) && connCheck (level13.getD 2725 dflt) &&
    !graphPlanarDecision (level13.getD 2725 dflt)) = true := by
  decide +kernel

theorem props13_2726 : (graphEndpointDecision (level13.getD 2726 dflt) && connCheck (level13.getD 2726 dflt) &&
    !graphPlanarDecision (level13.getD 2726 dflt)) = true := by
  decide +kernel

theorem props13_2727 : (graphEndpointDecision (level13.getD 2727 dflt) && connCheck (level13.getD 2727 dflt) &&
    !graphPlanarDecision (level13.getD 2727 dflt)) = true := by
  decide +kernel

theorem props13_2728 : (graphEndpointDecision (level13.getD 2728 dflt) && connCheck (level13.getD 2728 dflt) &&
    !graphPlanarDecision (level13.getD 2728 dflt)) = true := by
  decide +kernel

theorem props13_2729 : (graphEndpointDecision (level13.getD 2729 dflt) && connCheck (level13.getD 2729 dflt) &&
    !graphPlanarDecision (level13.getD 2729 dflt)) = true := by
  decide +kernel

theorem props13_chunk272 : ∀ i ∈ List.range' 2720 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 2720 ∨ i = 2721 ∨ i = 2722 ∨ i = 2723 ∨ i = 2724 ∨ i = 2725 ∨ i = 2726 ∨ i = 2727 ∨ i = 2728 ∨ i = 2729 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_2720, props13_2721, props13_2722, props13_2723, props13_2724, props13_2725, props13_2726, props13_2727, props13_2728, props13_2729]

end SymPlGH.Paper.Census
