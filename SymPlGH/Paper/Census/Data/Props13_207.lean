module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_2070 : (graphEndpointDecision (level13.getD 2070 dflt) && connCheck (level13.getD 2070 dflt) &&
    !graphPlanarDecision (level13.getD 2070 dflt)) = true := by
  decide +kernel

theorem props13_2071 : (graphEndpointDecision (level13.getD 2071 dflt) && connCheck (level13.getD 2071 dflt) &&
    !graphPlanarDecision (level13.getD 2071 dflt)) = true := by
  decide +kernel

theorem props13_2072 : (graphEndpointDecision (level13.getD 2072 dflt) && connCheck (level13.getD 2072 dflt) &&
    !graphPlanarDecision (level13.getD 2072 dflt)) = true := by
  decide +kernel

theorem props13_2073 : (graphEndpointDecision (level13.getD 2073 dflt) && connCheck (level13.getD 2073 dflt) &&
    !graphPlanarDecision (level13.getD 2073 dflt)) = true := by
  decide +kernel

theorem props13_2074 : (graphEndpointDecision (level13.getD 2074 dflt) && connCheck (level13.getD 2074 dflt) &&
    !graphPlanarDecision (level13.getD 2074 dflt)) = true := by
  decide +kernel

theorem props13_2075 : (graphEndpointDecision (level13.getD 2075 dflt) && connCheck (level13.getD 2075 dflt) &&
    !graphPlanarDecision (level13.getD 2075 dflt)) = true := by
  decide +kernel

theorem props13_2076 : (graphEndpointDecision (level13.getD 2076 dflt) && connCheck (level13.getD 2076 dflt) &&
    !graphPlanarDecision (level13.getD 2076 dflt)) = true := by
  decide +kernel

theorem props13_2077 : (graphEndpointDecision (level13.getD 2077 dflt) && connCheck (level13.getD 2077 dflt) &&
    !graphPlanarDecision (level13.getD 2077 dflt)) = true := by
  decide +kernel

theorem props13_2078 : (graphEndpointDecision (level13.getD 2078 dflt) && connCheck (level13.getD 2078 dflt) &&
    !graphPlanarDecision (level13.getD 2078 dflt)) = true := by
  decide +kernel

theorem props13_2079 : (graphEndpointDecision (level13.getD 2079 dflt) && connCheck (level13.getD 2079 dflt) &&
    !graphPlanarDecision (level13.getD 2079 dflt)) = true := by
  decide +kernel

theorem props13_chunk207 : ∀ i ∈ List.range' 2070 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 2070 ∨ i = 2071 ∨ i = 2072 ∨ i = 2073 ∨ i = 2074 ∨ i = 2075 ∨ i = 2076 ∨ i = 2077 ∨ i = 2078 ∨ i = 2079 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_2070, props13_2071, props13_2072, props13_2073, props13_2074, props13_2075, props13_2076, props13_2077, props13_2078, props13_2079]

end SymPlGH.Paper.Census
