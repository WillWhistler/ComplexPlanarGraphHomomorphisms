module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_2800 : (graphEndpointDecision (level13.getD 2800 dflt) && connCheck (level13.getD 2800 dflt) &&
    !graphPlanarDecision (level13.getD 2800 dflt)) = true := by
  decide +kernel

theorem props13_2801 : (graphEndpointDecision (level13.getD 2801 dflt) && connCheck (level13.getD 2801 dflt) &&
    !graphPlanarDecision (level13.getD 2801 dflt)) = true := by
  decide +kernel

theorem props13_2802 : (graphEndpointDecision (level13.getD 2802 dflt) && connCheck (level13.getD 2802 dflt) &&
    !graphPlanarDecision (level13.getD 2802 dflt)) = true := by
  decide +kernel

theorem props13_2803 : (graphEndpointDecision (level13.getD 2803 dflt) && connCheck (level13.getD 2803 dflt) &&
    !graphPlanarDecision (level13.getD 2803 dflt)) = true := by
  decide +kernel

theorem props13_2804 : (graphEndpointDecision (level13.getD 2804 dflt) && connCheck (level13.getD 2804 dflt) &&
    !graphPlanarDecision (level13.getD 2804 dflt)) = true := by
  decide +kernel

theorem props13_2805 : (graphEndpointDecision (level13.getD 2805 dflt) && connCheck (level13.getD 2805 dflt) &&
    !graphPlanarDecision (level13.getD 2805 dflt)) = true := by
  decide +kernel

theorem props13_2806 : (graphEndpointDecision (level13.getD 2806 dflt) && connCheck (level13.getD 2806 dflt) &&
    !graphPlanarDecision (level13.getD 2806 dflt)) = true := by
  decide +kernel

theorem props13_2807 : (graphEndpointDecision (level13.getD 2807 dflt) && connCheck (level13.getD 2807 dflt) &&
    !graphPlanarDecision (level13.getD 2807 dflt)) = true := by
  decide +kernel

theorem props13_2808 : (graphEndpointDecision (level13.getD 2808 dflt) && connCheck (level13.getD 2808 dflt) &&
    !graphPlanarDecision (level13.getD 2808 dflt)) = true := by
  decide +kernel

theorem props13_2809 : (graphEndpointDecision (level13.getD 2809 dflt) && connCheck (level13.getD 2809 dflt) &&
    !graphPlanarDecision (level13.getD 2809 dflt)) = true := by
  decide +kernel

theorem props13_chunk280 : ∀ i ∈ List.range' 2800 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 2800 ∨ i = 2801 ∨ i = 2802 ∨ i = 2803 ∨ i = 2804 ∨ i = 2805 ∨ i = 2806 ∨ i = 2807 ∨ i = 2808 ∨ i = 2809 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_2800, props13_2801, props13_2802, props13_2803, props13_2804, props13_2805, props13_2806, props13_2807, props13_2808, props13_2809]

end SymPlGH.Paper.Census
