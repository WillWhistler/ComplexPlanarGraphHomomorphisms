module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_3900 : (graphEndpointDecision (level13.getD 3900 dflt) && connCheck (level13.getD 3900 dflt) &&
    !graphPlanarDecision (level13.getD 3900 dflt)) = true := by
  decide +kernel

theorem props13_3901 : (graphEndpointDecision (level13.getD 3901 dflt) && connCheck (level13.getD 3901 dflt) &&
    !graphPlanarDecision (level13.getD 3901 dflt)) = true := by
  decide +kernel

theorem props13_3902 : (graphEndpointDecision (level13.getD 3902 dflt) && connCheck (level13.getD 3902 dflt) &&
    !graphPlanarDecision (level13.getD 3902 dflt)) = true := by
  decide +kernel

theorem props13_3903 : (graphEndpointDecision (level13.getD 3903 dflt) && connCheck (level13.getD 3903 dflt) &&
    !graphPlanarDecision (level13.getD 3903 dflt)) = true := by
  decide +kernel

theorem props13_3904 : (graphEndpointDecision (level13.getD 3904 dflt) && connCheck (level13.getD 3904 dflt) &&
    !graphPlanarDecision (level13.getD 3904 dflt)) = true := by
  decide +kernel

theorem props13_3905 : (graphEndpointDecision (level13.getD 3905 dflt) && connCheck (level13.getD 3905 dflt) &&
    !graphPlanarDecision (level13.getD 3905 dflt)) = true := by
  decide +kernel

theorem props13_3906 : (graphEndpointDecision (level13.getD 3906 dflt) && connCheck (level13.getD 3906 dflt) &&
    !graphPlanarDecision (level13.getD 3906 dflt)) = true := by
  decide +kernel

theorem props13_3907 : (graphEndpointDecision (level13.getD 3907 dflt) && connCheck (level13.getD 3907 dflt) &&
    !graphPlanarDecision (level13.getD 3907 dflt)) = true := by
  decide +kernel

theorem props13_3908 : (graphEndpointDecision (level13.getD 3908 dflt) && connCheck (level13.getD 3908 dflt) &&
    !graphPlanarDecision (level13.getD 3908 dflt)) = true := by
  decide +kernel

theorem props13_3909 : (graphEndpointDecision (level13.getD 3909 dflt) && connCheck (level13.getD 3909 dflt) &&
    !graphPlanarDecision (level13.getD 3909 dflt)) = true := by
  decide +kernel

theorem props13_chunk390 : ∀ i ∈ List.range' 3900 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 3900 ∨ i = 3901 ∨ i = 3902 ∨ i = 3903 ∨ i = 3904 ∨ i = 3905 ∨ i = 3906 ∨ i = 3907 ∨ i = 3908 ∨ i = 3909 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_3900, props13_3901, props13_3902, props13_3903, props13_3904, props13_3905, props13_3906, props13_3907, props13_3908, props13_3909]

end SymPlGH.Paper.Census
