module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_900 : (graphEndpointDecision (level13.getD 900 dflt) && connCheck (level13.getD 900 dflt) &&
    !graphPlanarDecision (level13.getD 900 dflt)) = true := by
  decide +kernel

theorem props13_901 : (graphEndpointDecision (level13.getD 901 dflt) && connCheck (level13.getD 901 dflt) &&
    !graphPlanarDecision (level13.getD 901 dflt)) = true := by
  decide +kernel

theorem props13_902 : (graphEndpointDecision (level13.getD 902 dflt) && connCheck (level13.getD 902 dflt) &&
    !graphPlanarDecision (level13.getD 902 dflt)) = true := by
  decide +kernel

theorem props13_903 : (graphEndpointDecision (level13.getD 903 dflt) && connCheck (level13.getD 903 dflt) &&
    !graphPlanarDecision (level13.getD 903 dflt)) = true := by
  decide +kernel

theorem props13_904 : (graphEndpointDecision (level13.getD 904 dflt) && connCheck (level13.getD 904 dflt) &&
    !graphPlanarDecision (level13.getD 904 dflt)) = true := by
  decide +kernel

theorem props13_905 : (graphEndpointDecision (level13.getD 905 dflt) && connCheck (level13.getD 905 dflt) &&
    !graphPlanarDecision (level13.getD 905 dflt)) = true := by
  decide +kernel

theorem props13_906 : (graphEndpointDecision (level13.getD 906 dflt) && connCheck (level13.getD 906 dflt) &&
    !graphPlanarDecision (level13.getD 906 dflt)) = true := by
  decide +kernel

theorem props13_907 : (graphEndpointDecision (level13.getD 907 dflt) && connCheck (level13.getD 907 dflt) &&
    !graphPlanarDecision (level13.getD 907 dflt)) = true := by
  decide +kernel

theorem props13_908 : (graphEndpointDecision (level13.getD 908 dflt) && connCheck (level13.getD 908 dflt) &&
    !graphPlanarDecision (level13.getD 908 dflt)) = true := by
  decide +kernel

theorem props13_909 : (graphEndpointDecision (level13.getD 909 dflt) && connCheck (level13.getD 909 dflt) &&
    !graphPlanarDecision (level13.getD 909 dflt)) = true := by
  decide +kernel

theorem props13_chunk90 : ∀ i ∈ List.range' 900 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 900 ∨ i = 901 ∨ i = 902 ∨ i = 903 ∨ i = 904 ∨ i = 905 ∨ i = 906 ∨ i = 907 ∨ i = 908 ∨ i = 909 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_900, props13_901, props13_902, props13_903, props13_904, props13_905, props13_906, props13_907, props13_908, props13_909]

end SymPlGH.Paper.Census
