module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_3630 : (graphEndpointDecision (level13.getD 3630 dflt) && connCheck (level13.getD 3630 dflt) &&
    !graphPlanarDecision (level13.getD 3630 dflt)) = true := by
  decide +kernel

theorem props13_3631 : (graphEndpointDecision (level13.getD 3631 dflt) && connCheck (level13.getD 3631 dflt) &&
    !graphPlanarDecision (level13.getD 3631 dflt)) = true := by
  decide +kernel

theorem props13_3632 : (graphEndpointDecision (level13.getD 3632 dflt) && connCheck (level13.getD 3632 dflt) &&
    !graphPlanarDecision (level13.getD 3632 dflt)) = true := by
  decide +kernel

theorem props13_3633 : (graphEndpointDecision (level13.getD 3633 dflt) && connCheck (level13.getD 3633 dflt) &&
    !graphPlanarDecision (level13.getD 3633 dflt)) = true := by
  decide +kernel

theorem props13_3634 : (graphEndpointDecision (level13.getD 3634 dflt) && connCheck (level13.getD 3634 dflt) &&
    !graphPlanarDecision (level13.getD 3634 dflt)) = true := by
  decide +kernel

theorem props13_3635 : (graphEndpointDecision (level13.getD 3635 dflt) && connCheck (level13.getD 3635 dflt) &&
    !graphPlanarDecision (level13.getD 3635 dflt)) = true := by
  decide +kernel

theorem props13_3636 : (graphEndpointDecision (level13.getD 3636 dflt) && connCheck (level13.getD 3636 dflt) &&
    !graphPlanarDecision (level13.getD 3636 dflt)) = true := by
  decide +kernel

theorem props13_3637 : (graphEndpointDecision (level13.getD 3637 dflt) && connCheck (level13.getD 3637 dflt) &&
    !graphPlanarDecision (level13.getD 3637 dflt)) = true := by
  decide +kernel

theorem props13_3638 : (graphEndpointDecision (level13.getD 3638 dflt) && connCheck (level13.getD 3638 dflt) &&
    !graphPlanarDecision (level13.getD 3638 dflt)) = true := by
  decide +kernel

theorem props13_3639 : (graphEndpointDecision (level13.getD 3639 dflt) && connCheck (level13.getD 3639 dflt) &&
    !graphPlanarDecision (level13.getD 3639 dflt)) = true := by
  decide +kernel

theorem props13_chunk363 : ∀ i ∈ List.range' 3630 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 3630 ∨ i = 3631 ∨ i = 3632 ∨ i = 3633 ∨ i = 3634 ∨ i = 3635 ∨ i = 3636 ∨ i = 3637 ∨ i = 3638 ∨ i = 3639 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_3630, props13_3631, props13_3632, props13_3633, props13_3634, props13_3635, props13_3636, props13_3637, props13_3638, props13_3639]

end SymPlGH.Paper.Census
