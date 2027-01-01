module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_3670 : (graphEndpointDecision (level13.getD 3670 dflt) && connCheck (level13.getD 3670 dflt) &&
    !graphPlanarDecision (level13.getD 3670 dflt)) = true := by
  decide +kernel

theorem props13_3671 : (graphEndpointDecision (level13.getD 3671 dflt) && connCheck (level13.getD 3671 dflt) &&
    !graphPlanarDecision (level13.getD 3671 dflt)) = true := by
  decide +kernel

theorem props13_3672 : (graphEndpointDecision (level13.getD 3672 dflt) && connCheck (level13.getD 3672 dflt) &&
    !graphPlanarDecision (level13.getD 3672 dflt)) = true := by
  decide +kernel

theorem props13_3673 : (graphEndpointDecision (level13.getD 3673 dflt) && connCheck (level13.getD 3673 dflt) &&
    !graphPlanarDecision (level13.getD 3673 dflt)) = true := by
  decide +kernel

theorem props13_3674 : (graphEndpointDecision (level13.getD 3674 dflt) && connCheck (level13.getD 3674 dflt) &&
    !graphPlanarDecision (level13.getD 3674 dflt)) = true := by
  decide +kernel

theorem props13_3675 : (graphEndpointDecision (level13.getD 3675 dflt) && connCheck (level13.getD 3675 dflt) &&
    !graphPlanarDecision (level13.getD 3675 dflt)) = true := by
  decide +kernel

theorem props13_3676 : (graphEndpointDecision (level13.getD 3676 dflt) && connCheck (level13.getD 3676 dflt) &&
    !graphPlanarDecision (level13.getD 3676 dflt)) = true := by
  decide +kernel

theorem props13_3677 : (graphEndpointDecision (level13.getD 3677 dflt) && connCheck (level13.getD 3677 dflt) &&
    !graphPlanarDecision (level13.getD 3677 dflt)) = true := by
  decide +kernel

theorem props13_3678 : (graphEndpointDecision (level13.getD 3678 dflt) && connCheck (level13.getD 3678 dflt) &&
    !graphPlanarDecision (level13.getD 3678 dflt)) = true := by
  decide +kernel

theorem props13_3679 : (graphEndpointDecision (level13.getD 3679 dflt) && connCheck (level13.getD 3679 dflt) &&
    !graphPlanarDecision (level13.getD 3679 dflt)) = true := by
  decide +kernel

theorem props13_chunk367 : ∀ i ∈ List.range' 3670 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 3670 ∨ i = 3671 ∨ i = 3672 ∨ i = 3673 ∨ i = 3674 ∨ i = 3675 ∨ i = 3676 ∨ i = 3677 ∨ i = 3678 ∨ i = 3679 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_3670, props13_3671, props13_3672, props13_3673, props13_3674, props13_3675, props13_3676, props13_3677, props13_3678, props13_3679]

end SymPlGH.Paper.Census
