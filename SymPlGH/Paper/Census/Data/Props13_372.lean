module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_3720 : (graphEndpointDecision (level13.getD 3720 dflt) && connCheck (level13.getD 3720 dflt) &&
    !graphPlanarDecision (level13.getD 3720 dflt)) = true := by
  decide +kernel

theorem props13_3721 : (graphEndpointDecision (level13.getD 3721 dflt) && connCheck (level13.getD 3721 dflt) &&
    !graphPlanarDecision (level13.getD 3721 dflt)) = true := by
  decide +kernel

theorem props13_3722 : (graphEndpointDecision (level13.getD 3722 dflt) && connCheck (level13.getD 3722 dflt) &&
    !graphPlanarDecision (level13.getD 3722 dflt)) = true := by
  decide +kernel

theorem props13_3723 : (graphEndpointDecision (level13.getD 3723 dflt) && connCheck (level13.getD 3723 dflt) &&
    !graphPlanarDecision (level13.getD 3723 dflt)) = true := by
  decide +kernel

theorem props13_3724 : (graphEndpointDecision (level13.getD 3724 dflt) && connCheck (level13.getD 3724 dflt) &&
    !graphPlanarDecision (level13.getD 3724 dflt)) = true := by
  decide +kernel

theorem props13_3725 : (graphEndpointDecision (level13.getD 3725 dflt) && connCheck (level13.getD 3725 dflt) &&
    !graphPlanarDecision (level13.getD 3725 dflt)) = true := by
  decide +kernel

theorem props13_3726 : (graphEndpointDecision (level13.getD 3726 dflt) && connCheck (level13.getD 3726 dflt) &&
    !graphPlanarDecision (level13.getD 3726 dflt)) = true := by
  decide +kernel

theorem props13_3727 : (graphEndpointDecision (level13.getD 3727 dflt) && connCheck (level13.getD 3727 dflt) &&
    !graphPlanarDecision (level13.getD 3727 dflt)) = true := by
  decide +kernel

theorem props13_3728 : (graphEndpointDecision (level13.getD 3728 dflt) && connCheck (level13.getD 3728 dflt) &&
    !graphPlanarDecision (level13.getD 3728 dflt)) = true := by
  decide +kernel

theorem props13_3729 : (graphEndpointDecision (level13.getD 3729 dflt) && connCheck (level13.getD 3729 dflt) &&
    !graphPlanarDecision (level13.getD 3729 dflt)) = true := by
  decide +kernel

theorem props13_chunk372 : ∀ i ∈ List.range' 3720 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 3720 ∨ i = 3721 ∨ i = 3722 ∨ i = 3723 ∨ i = 3724 ∨ i = 3725 ∨ i = 3726 ∨ i = 3727 ∨ i = 3728 ∨ i = 3729 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_3720, props13_3721, props13_3722, props13_3723, props13_3724, props13_3725, props13_3726, props13_3727, props13_3728, props13_3729]

end SymPlGH.Paper.Census
