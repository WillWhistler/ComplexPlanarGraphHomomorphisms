module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_3800 : (graphEndpointDecision (level13.getD 3800 dflt) && connCheck (level13.getD 3800 dflt) &&
    !graphPlanarDecision (level13.getD 3800 dflt)) = true := by
  decide +kernel

theorem props13_3801 : (graphEndpointDecision (level13.getD 3801 dflt) && connCheck (level13.getD 3801 dflt) &&
    !graphPlanarDecision (level13.getD 3801 dflt)) = true := by
  decide +kernel

theorem props13_3802 : (graphEndpointDecision (level13.getD 3802 dflt) && connCheck (level13.getD 3802 dflt) &&
    !graphPlanarDecision (level13.getD 3802 dflt)) = true := by
  decide +kernel

theorem props13_3803 : (graphEndpointDecision (level13.getD 3803 dflt) && connCheck (level13.getD 3803 dflt) &&
    !graphPlanarDecision (level13.getD 3803 dflt)) = true := by
  decide +kernel

theorem props13_3804 : (graphEndpointDecision (level13.getD 3804 dflt) && connCheck (level13.getD 3804 dflt) &&
    !graphPlanarDecision (level13.getD 3804 dflt)) = true := by
  decide +kernel

theorem props13_3805 : (graphEndpointDecision (level13.getD 3805 dflt) && connCheck (level13.getD 3805 dflt) &&
    !graphPlanarDecision (level13.getD 3805 dflt)) = true := by
  decide +kernel

theorem props13_3806 : (graphEndpointDecision (level13.getD 3806 dflt) && connCheck (level13.getD 3806 dflt) &&
    !graphPlanarDecision (level13.getD 3806 dflt)) = true := by
  decide +kernel

theorem props13_3807 : (graphEndpointDecision (level13.getD 3807 dflt) && connCheck (level13.getD 3807 dflt) &&
    !graphPlanarDecision (level13.getD 3807 dflt)) = true := by
  decide +kernel

theorem props13_3808 : (graphEndpointDecision (level13.getD 3808 dflt) && connCheck (level13.getD 3808 dflt) &&
    !graphPlanarDecision (level13.getD 3808 dflt)) = true := by
  decide +kernel

theorem props13_3809 : (graphEndpointDecision (level13.getD 3809 dflt) && connCheck (level13.getD 3809 dflt) &&
    !graphPlanarDecision (level13.getD 3809 dflt)) = true := by
  decide +kernel

theorem props13_chunk380 : ∀ i ∈ List.range' 3800 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 3800 ∨ i = 3801 ∨ i = 3802 ∨ i = 3803 ∨ i = 3804 ∨ i = 3805 ∨ i = 3806 ∨ i = 3807 ∨ i = 3808 ∨ i = 3809 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_3800, props13_3801, props13_3802, props13_3803, props13_3804, props13_3805, props13_3806, props13_3807, props13_3808, props13_3809]

end SymPlGH.Paper.Census
