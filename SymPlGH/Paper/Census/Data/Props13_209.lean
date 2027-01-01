module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_2090 : (graphEndpointDecision (level13.getD 2090 dflt) && connCheck (level13.getD 2090 dflt) &&
    !graphPlanarDecision (level13.getD 2090 dflt)) = true := by
  decide +kernel

theorem props13_2091 : (graphEndpointDecision (level13.getD 2091 dflt) && connCheck (level13.getD 2091 dflt) &&
    !graphPlanarDecision (level13.getD 2091 dflt)) = true := by
  decide +kernel

theorem props13_2092 : (graphEndpointDecision (level13.getD 2092 dflt) && connCheck (level13.getD 2092 dflt) &&
    !graphPlanarDecision (level13.getD 2092 dflt)) = true := by
  decide +kernel

theorem props13_2093 : (graphEndpointDecision (level13.getD 2093 dflt) && connCheck (level13.getD 2093 dflt) &&
    !graphPlanarDecision (level13.getD 2093 dflt)) = true := by
  decide +kernel

theorem props13_2094 : (graphEndpointDecision (level13.getD 2094 dflt) && connCheck (level13.getD 2094 dflt) &&
    !graphPlanarDecision (level13.getD 2094 dflt)) = true := by
  decide +kernel

theorem props13_2095 : (graphEndpointDecision (level13.getD 2095 dflt) && connCheck (level13.getD 2095 dflt) &&
    !graphPlanarDecision (level13.getD 2095 dflt)) = true := by
  decide +kernel

theorem props13_2096 : (graphEndpointDecision (level13.getD 2096 dflt) && connCheck (level13.getD 2096 dflt) &&
    !graphPlanarDecision (level13.getD 2096 dflt)) = true := by
  decide +kernel

theorem props13_2097 : (graphEndpointDecision (level13.getD 2097 dflt) && connCheck (level13.getD 2097 dflt) &&
    !graphPlanarDecision (level13.getD 2097 dflt)) = true := by
  decide +kernel

theorem props13_2098 : (graphEndpointDecision (level13.getD 2098 dflt) && connCheck (level13.getD 2098 dflt) &&
    !graphPlanarDecision (level13.getD 2098 dflt)) = true := by
  decide +kernel

theorem props13_2099 : (graphEndpointDecision (level13.getD 2099 dflt) && connCheck (level13.getD 2099 dflt) &&
    !graphPlanarDecision (level13.getD 2099 dflt)) = true := by
  decide +kernel

theorem props13_chunk209 : ∀ i ∈ List.range' 2090 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 2090 ∨ i = 2091 ∨ i = 2092 ∨ i = 2093 ∨ i = 2094 ∨ i = 2095 ∨ i = 2096 ∨ i = 2097 ∨ i = 2098 ∨ i = 2099 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_2090, props13_2091, props13_2092, props13_2093, props13_2094, props13_2095, props13_2096, props13_2097, props13_2098, props13_2099]

end SymPlGH.Paper.Census
