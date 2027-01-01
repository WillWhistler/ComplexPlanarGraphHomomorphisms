module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_3810 : (graphEndpointDecision (level13.getD 3810 dflt) && connCheck (level13.getD 3810 dflt) &&
    !graphPlanarDecision (level13.getD 3810 dflt)) = true := by
  decide +kernel

theorem props13_3811 : (graphEndpointDecision (level13.getD 3811 dflt) && connCheck (level13.getD 3811 dflt) &&
    !graphPlanarDecision (level13.getD 3811 dflt)) = true := by
  decide +kernel

theorem props13_3812 : (graphEndpointDecision (level13.getD 3812 dflt) && connCheck (level13.getD 3812 dflt) &&
    !graphPlanarDecision (level13.getD 3812 dflt)) = true := by
  decide +kernel

theorem props13_3813 : (graphEndpointDecision (level13.getD 3813 dflt) && connCheck (level13.getD 3813 dflt) &&
    !graphPlanarDecision (level13.getD 3813 dflt)) = true := by
  decide +kernel

theorem props13_3814 : (graphEndpointDecision (level13.getD 3814 dflt) && connCheck (level13.getD 3814 dflt) &&
    !graphPlanarDecision (level13.getD 3814 dflt)) = true := by
  decide +kernel

theorem props13_3815 : (graphEndpointDecision (level13.getD 3815 dflt) && connCheck (level13.getD 3815 dflt) &&
    !graphPlanarDecision (level13.getD 3815 dflt)) = true := by
  decide +kernel

theorem props13_3816 : (graphEndpointDecision (level13.getD 3816 dflt) && connCheck (level13.getD 3816 dflt) &&
    !graphPlanarDecision (level13.getD 3816 dflt)) = true := by
  decide +kernel

theorem props13_3817 : (graphEndpointDecision (level13.getD 3817 dflt) && connCheck (level13.getD 3817 dflt) &&
    !graphPlanarDecision (level13.getD 3817 dflt)) = true := by
  decide +kernel

theorem props13_3818 : (graphEndpointDecision (level13.getD 3818 dflt) && connCheck (level13.getD 3818 dflt) &&
    !graphPlanarDecision (level13.getD 3818 dflt)) = true := by
  decide +kernel

theorem props13_3819 : (graphEndpointDecision (level13.getD 3819 dflt) && connCheck (level13.getD 3819 dflt) &&
    !graphPlanarDecision (level13.getD 3819 dflt)) = true := by
  decide +kernel

theorem props13_chunk381 : ∀ i ∈ List.range' 3810 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 3810 ∨ i = 3811 ∨ i = 3812 ∨ i = 3813 ∨ i = 3814 ∨ i = 3815 ∨ i = 3816 ∨ i = 3817 ∨ i = 3818 ∨ i = 3819 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_3810, props13_3811, props13_3812, props13_3813, props13_3814, props13_3815, props13_3816, props13_3817, props13_3818, props13_3819]

end SymPlGH.Paper.Census
