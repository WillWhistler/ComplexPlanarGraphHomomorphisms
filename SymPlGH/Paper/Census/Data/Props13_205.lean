module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_2050 : (graphEndpointDecision (level13.getD 2050 dflt) && connCheck (level13.getD 2050 dflt) &&
    !graphPlanarDecision (level13.getD 2050 dflt)) = true := by
  decide +kernel

theorem props13_2051 : (graphEndpointDecision (level13.getD 2051 dflt) && connCheck (level13.getD 2051 dflt) &&
    !graphPlanarDecision (level13.getD 2051 dflt)) = true := by
  decide +kernel

theorem props13_2052 : (graphEndpointDecision (level13.getD 2052 dflt) && connCheck (level13.getD 2052 dflt) &&
    !graphPlanarDecision (level13.getD 2052 dflt)) = true := by
  decide +kernel

theorem props13_2053 : (graphEndpointDecision (level13.getD 2053 dflt) && connCheck (level13.getD 2053 dflt) &&
    !graphPlanarDecision (level13.getD 2053 dflt)) = true := by
  decide +kernel

theorem props13_2054 : (graphEndpointDecision (level13.getD 2054 dflt) && connCheck (level13.getD 2054 dflt) &&
    !graphPlanarDecision (level13.getD 2054 dflt)) = true := by
  decide +kernel

theorem props13_2055 : (graphEndpointDecision (level13.getD 2055 dflt) && connCheck (level13.getD 2055 dflt) &&
    !graphPlanarDecision (level13.getD 2055 dflt)) = true := by
  decide +kernel

theorem props13_2056 : (graphEndpointDecision (level13.getD 2056 dflt) && connCheck (level13.getD 2056 dflt) &&
    !graphPlanarDecision (level13.getD 2056 dflt)) = true := by
  decide +kernel

theorem props13_2057 : (graphEndpointDecision (level13.getD 2057 dflt) && connCheck (level13.getD 2057 dflt) &&
    !graphPlanarDecision (level13.getD 2057 dflt)) = true := by
  decide +kernel

theorem props13_2058 : (graphEndpointDecision (level13.getD 2058 dflt) && connCheck (level13.getD 2058 dflt) &&
    !graphPlanarDecision (level13.getD 2058 dflt)) = true := by
  decide +kernel

theorem props13_2059 : (graphEndpointDecision (level13.getD 2059 dflt) && connCheck (level13.getD 2059 dflt) &&
    !graphPlanarDecision (level13.getD 2059 dflt)) = true := by
  decide +kernel

theorem props13_chunk205 : ∀ i ∈ List.range' 2050 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 2050 ∨ i = 2051 ∨ i = 2052 ∨ i = 2053 ∨ i = 2054 ∨ i = 2055 ∨ i = 2056 ∨ i = 2057 ∨ i = 2058 ∨ i = 2059 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_2050, props13_2051, props13_2052, props13_2053, props13_2054, props13_2055, props13_2056, props13_2057, props13_2058, props13_2059]

end SymPlGH.Paper.Census
