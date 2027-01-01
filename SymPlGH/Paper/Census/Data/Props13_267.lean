module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_2670 : (graphEndpointDecision (level13.getD 2670 dflt) && connCheck (level13.getD 2670 dflt) &&
    !graphPlanarDecision (level13.getD 2670 dflt)) = true := by
  decide +kernel

theorem props13_2671 : (graphEndpointDecision (level13.getD 2671 dflt) && connCheck (level13.getD 2671 dflt) &&
    !graphPlanarDecision (level13.getD 2671 dflt)) = true := by
  decide +kernel

theorem props13_2672 : (graphEndpointDecision (level13.getD 2672 dflt) && connCheck (level13.getD 2672 dflt) &&
    !graphPlanarDecision (level13.getD 2672 dflt)) = true := by
  decide +kernel

theorem props13_2673 : (graphEndpointDecision (level13.getD 2673 dflt) && connCheck (level13.getD 2673 dflt) &&
    !graphPlanarDecision (level13.getD 2673 dflt)) = true := by
  decide +kernel

theorem props13_2674 : (graphEndpointDecision (level13.getD 2674 dflt) && connCheck (level13.getD 2674 dflt) &&
    !graphPlanarDecision (level13.getD 2674 dflt)) = true := by
  decide +kernel

theorem props13_2675 : (graphEndpointDecision (level13.getD 2675 dflt) && connCheck (level13.getD 2675 dflt) &&
    !graphPlanarDecision (level13.getD 2675 dflt)) = true := by
  decide +kernel

theorem props13_2676 : (graphEndpointDecision (level13.getD 2676 dflt) && connCheck (level13.getD 2676 dflt) &&
    !graphPlanarDecision (level13.getD 2676 dflt)) = true := by
  decide +kernel

theorem props13_2677 : (graphEndpointDecision (level13.getD 2677 dflt) && connCheck (level13.getD 2677 dflt) &&
    !graphPlanarDecision (level13.getD 2677 dflt)) = true := by
  decide +kernel

theorem props13_2678 : (graphEndpointDecision (level13.getD 2678 dflt) && connCheck (level13.getD 2678 dflt) &&
    !graphPlanarDecision (level13.getD 2678 dflt)) = true := by
  decide +kernel

theorem props13_2679 : (graphEndpointDecision (level13.getD 2679 dflt) && connCheck (level13.getD 2679 dflt) &&
    !graphPlanarDecision (level13.getD 2679 dflt)) = true := by
  decide +kernel

theorem props13_chunk267 : ∀ i ∈ List.range' 2670 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 2670 ∨ i = 2671 ∨ i = 2672 ∨ i = 2673 ∨ i = 2674 ∨ i = 2675 ∨ i = 2676 ∨ i = 2677 ∨ i = 2678 ∨ i = 2679 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_2670, props13_2671, props13_2672, props13_2673, props13_2674, props13_2675, props13_2676, props13_2677, props13_2678, props13_2679]

end SymPlGH.Paper.Census
