module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_3830 : (graphEndpointDecision (level13.getD 3830 dflt) && connCheck (level13.getD 3830 dflt) &&
    !graphPlanarDecision (level13.getD 3830 dflt)) = true := by
  decide +kernel

theorem props13_3831 : (graphEndpointDecision (level13.getD 3831 dflt) && connCheck (level13.getD 3831 dflt) &&
    !graphPlanarDecision (level13.getD 3831 dflt)) = true := by
  decide +kernel

theorem props13_3832 : (graphEndpointDecision (level13.getD 3832 dflt) && connCheck (level13.getD 3832 dflt) &&
    !graphPlanarDecision (level13.getD 3832 dflt)) = true := by
  decide +kernel

theorem props13_3833 : (graphEndpointDecision (level13.getD 3833 dflt) && connCheck (level13.getD 3833 dflt) &&
    !graphPlanarDecision (level13.getD 3833 dflt)) = true := by
  decide +kernel

theorem props13_3834 : (graphEndpointDecision (level13.getD 3834 dflt) && connCheck (level13.getD 3834 dflt) &&
    !graphPlanarDecision (level13.getD 3834 dflt)) = true := by
  decide +kernel

theorem props13_3835 : (graphEndpointDecision (level13.getD 3835 dflt) && connCheck (level13.getD 3835 dflt) &&
    !graphPlanarDecision (level13.getD 3835 dflt)) = true := by
  decide +kernel

theorem props13_3836 : (graphEndpointDecision (level13.getD 3836 dflt) && connCheck (level13.getD 3836 dflt) &&
    !graphPlanarDecision (level13.getD 3836 dflt)) = true := by
  decide +kernel

theorem props13_3837 : (graphEndpointDecision (level13.getD 3837 dflt) && connCheck (level13.getD 3837 dflt) &&
    !graphPlanarDecision (level13.getD 3837 dflt)) = true := by
  decide +kernel

theorem props13_3838 : (graphEndpointDecision (level13.getD 3838 dflt) && connCheck (level13.getD 3838 dflt) &&
    !graphPlanarDecision (level13.getD 3838 dflt)) = true := by
  decide +kernel

theorem props13_3839 : (graphEndpointDecision (level13.getD 3839 dflt) && connCheck (level13.getD 3839 dflt) &&
    !graphPlanarDecision (level13.getD 3839 dflt)) = true := by
  decide +kernel

theorem props13_chunk383 : ∀ i ∈ List.range' 3830 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 3830 ∨ i = 3831 ∨ i = 3832 ∨ i = 3833 ∨ i = 3834 ∨ i = 3835 ∨ i = 3836 ∨ i = 3837 ∨ i = 3838 ∨ i = 3839 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_3830, props13_3831, props13_3832, props13_3833, props13_3834, props13_3835, props13_3836, props13_3837, props13_3838, props13_3839]

end SymPlGH.Paper.Census
