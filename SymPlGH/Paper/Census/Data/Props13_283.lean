module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_2830 : (graphEndpointDecision (level13.getD 2830 dflt) && connCheck (level13.getD 2830 dflt) &&
    !graphPlanarDecision (level13.getD 2830 dflt)) = true := by
  decide +kernel

theorem props13_2831 : (graphEndpointDecision (level13.getD 2831 dflt) && connCheck (level13.getD 2831 dflt) &&
    !graphPlanarDecision (level13.getD 2831 dflt)) = true := by
  decide +kernel

theorem props13_2832 : (graphEndpointDecision (level13.getD 2832 dflt) && connCheck (level13.getD 2832 dflt) &&
    !graphPlanarDecision (level13.getD 2832 dflt)) = true := by
  decide +kernel

theorem props13_2833 : (graphEndpointDecision (level13.getD 2833 dflt) && connCheck (level13.getD 2833 dflt) &&
    !graphPlanarDecision (level13.getD 2833 dflt)) = true := by
  decide +kernel

theorem props13_2834 : (graphEndpointDecision (level13.getD 2834 dflt) && connCheck (level13.getD 2834 dflt) &&
    !graphPlanarDecision (level13.getD 2834 dflt)) = true := by
  decide +kernel

theorem props13_2835 : (graphEndpointDecision (level13.getD 2835 dflt) && connCheck (level13.getD 2835 dflt) &&
    !graphPlanarDecision (level13.getD 2835 dflt)) = true := by
  decide +kernel

theorem props13_2836 : (graphEndpointDecision (level13.getD 2836 dflt) && connCheck (level13.getD 2836 dflt) &&
    !graphPlanarDecision (level13.getD 2836 dflt)) = true := by
  decide +kernel

theorem props13_2837 : (graphEndpointDecision (level13.getD 2837 dflt) && connCheck (level13.getD 2837 dflt) &&
    !graphPlanarDecision (level13.getD 2837 dflt)) = true := by
  decide +kernel

theorem props13_2838 : (graphEndpointDecision (level13.getD 2838 dflt) && connCheck (level13.getD 2838 dflt) &&
    !graphPlanarDecision (level13.getD 2838 dflt)) = true := by
  decide +kernel

theorem props13_2839 : (graphEndpointDecision (level13.getD 2839 dflt) && connCheck (level13.getD 2839 dflt) &&
    !graphPlanarDecision (level13.getD 2839 dflt)) = true := by
  decide +kernel

theorem props13_chunk283 : ∀ i ∈ List.range' 2830 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 2830 ∨ i = 2831 ∨ i = 2832 ∨ i = 2833 ∨ i = 2834 ∨ i = 2835 ∨ i = 2836 ∨ i = 2837 ∨ i = 2838 ∨ i = 2839 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_2830, props13_2831, props13_2832, props13_2833, props13_2834, props13_2835, props13_2836, props13_2837, props13_2838, props13_2839]

end SymPlGH.Paper.Census
