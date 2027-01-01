module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_720 : (graphEndpointDecision (level13.getD 720 dflt) && connCheck (level13.getD 720 dflt) &&
    !graphPlanarDecision (level13.getD 720 dflt)) = true := by
  decide +kernel

theorem props13_721 : (graphEndpointDecision (level13.getD 721 dflt) && connCheck (level13.getD 721 dflt) &&
    !graphPlanarDecision (level13.getD 721 dflt)) = true := by
  decide +kernel

theorem props13_722 : (graphEndpointDecision (level13.getD 722 dflt) && connCheck (level13.getD 722 dflt) &&
    !graphPlanarDecision (level13.getD 722 dflt)) = true := by
  decide +kernel

theorem props13_723 : (graphEndpointDecision (level13.getD 723 dflt) && connCheck (level13.getD 723 dflt) &&
    !graphPlanarDecision (level13.getD 723 dflt)) = true := by
  decide +kernel

theorem props13_724 : (graphEndpointDecision (level13.getD 724 dflt) && connCheck (level13.getD 724 dflt) &&
    !graphPlanarDecision (level13.getD 724 dflt)) = true := by
  decide +kernel

theorem props13_725 : (graphEndpointDecision (level13.getD 725 dflt) && connCheck (level13.getD 725 dflt) &&
    !graphPlanarDecision (level13.getD 725 dflt)) = true := by
  decide +kernel

theorem props13_726 : (graphEndpointDecision (level13.getD 726 dflt) && connCheck (level13.getD 726 dflt) &&
    !graphPlanarDecision (level13.getD 726 dflt)) = true := by
  decide +kernel

theorem props13_727 : (graphEndpointDecision (level13.getD 727 dflt) && connCheck (level13.getD 727 dflt) &&
    !graphPlanarDecision (level13.getD 727 dflt)) = true := by
  decide +kernel

theorem props13_728 : (graphEndpointDecision (level13.getD 728 dflt) && connCheck (level13.getD 728 dflt) &&
    !graphPlanarDecision (level13.getD 728 dflt)) = true := by
  decide +kernel

theorem props13_729 : (graphEndpointDecision (level13.getD 729 dflt) && connCheck (level13.getD 729 dflt) &&
    !graphPlanarDecision (level13.getD 729 dflt)) = true := by
  decide +kernel

theorem props13_chunk72 : ∀ i ∈ List.range' 720 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 720 ∨ i = 721 ∨ i = 722 ∨ i = 723 ∨ i = 724 ∨ i = 725 ∨ i = 726 ∨ i = 727 ∨ i = 728 ∨ i = 729 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_720, props13_721, props13_722, props13_723, props13_724, props13_725, props13_726, props13_727, props13_728, props13_729]

end SymPlGH.Paper.Census
