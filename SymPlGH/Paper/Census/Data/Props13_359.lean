module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_3590 : (graphEndpointDecision (level13.getD 3590 dflt) && connCheck (level13.getD 3590 dflt) &&
    !graphPlanarDecision (level13.getD 3590 dflt)) = true := by
  decide +kernel

theorem props13_3591 : (graphEndpointDecision (level13.getD 3591 dflt) && connCheck (level13.getD 3591 dflt) &&
    !graphPlanarDecision (level13.getD 3591 dflt)) = true := by
  decide +kernel

theorem props13_3592 : (graphEndpointDecision (level13.getD 3592 dflt) && connCheck (level13.getD 3592 dflt) &&
    !graphPlanarDecision (level13.getD 3592 dflt)) = true := by
  decide +kernel

theorem props13_3593 : (graphEndpointDecision (level13.getD 3593 dflt) && connCheck (level13.getD 3593 dflt) &&
    !graphPlanarDecision (level13.getD 3593 dflt)) = true := by
  decide +kernel

theorem props13_3594 : (graphEndpointDecision (level13.getD 3594 dflt) && connCheck (level13.getD 3594 dflt) &&
    !graphPlanarDecision (level13.getD 3594 dflt)) = true := by
  decide +kernel

theorem props13_3595 : (graphEndpointDecision (level13.getD 3595 dflt) && connCheck (level13.getD 3595 dflt) &&
    !graphPlanarDecision (level13.getD 3595 dflt)) = true := by
  decide +kernel

theorem props13_3596 : (graphEndpointDecision (level13.getD 3596 dflt) && connCheck (level13.getD 3596 dflt) &&
    !graphPlanarDecision (level13.getD 3596 dflt)) = true := by
  decide +kernel

theorem props13_3597 : (graphEndpointDecision (level13.getD 3597 dflt) && connCheck (level13.getD 3597 dflt) &&
    !graphPlanarDecision (level13.getD 3597 dflt)) = true := by
  decide +kernel

theorem props13_3598 : (graphEndpointDecision (level13.getD 3598 dflt) && connCheck (level13.getD 3598 dflt) &&
    !graphPlanarDecision (level13.getD 3598 dflt)) = true := by
  decide +kernel

theorem props13_3599 : (graphEndpointDecision (level13.getD 3599 dflt) && connCheck (level13.getD 3599 dflt) &&
    !graphPlanarDecision (level13.getD 3599 dflt)) = true := by
  decide +kernel

theorem props13_chunk359 : ∀ i ∈ List.range' 3590 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 3590 ∨ i = 3591 ∨ i = 3592 ∨ i = 3593 ∨ i = 3594 ∨ i = 3595 ∨ i = 3596 ∨ i = 3597 ∨ i = 3598 ∨ i = 3599 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_3590, props13_3591, props13_3592, props13_3593, props13_3594, props13_3595, props13_3596, props13_3597, props13_3598, props13_3599]

end SymPlGH.Paper.Census
