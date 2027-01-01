module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_2170 : (graphEndpointDecision (level13.getD 2170 dflt) && connCheck (level13.getD 2170 dflt) &&
    !graphPlanarDecision (level13.getD 2170 dflt)) = true := by
  decide +kernel

theorem props13_2171 : (graphEndpointDecision (level13.getD 2171 dflt) && connCheck (level13.getD 2171 dflt) &&
    !graphPlanarDecision (level13.getD 2171 dflt)) = true := by
  decide +kernel

theorem props13_2172 : (graphEndpointDecision (level13.getD 2172 dflt) && connCheck (level13.getD 2172 dflt) &&
    !graphPlanarDecision (level13.getD 2172 dflt)) = true := by
  decide +kernel

theorem props13_2173 : (graphEndpointDecision (level13.getD 2173 dflt) && connCheck (level13.getD 2173 dflt) &&
    !graphPlanarDecision (level13.getD 2173 dflt)) = true := by
  decide +kernel

theorem props13_2174 : (graphEndpointDecision (level13.getD 2174 dflt) && connCheck (level13.getD 2174 dflt) &&
    !graphPlanarDecision (level13.getD 2174 dflt)) = true := by
  decide +kernel

theorem props13_2175 : (graphEndpointDecision (level13.getD 2175 dflt) && connCheck (level13.getD 2175 dflt) &&
    !graphPlanarDecision (level13.getD 2175 dflt)) = true := by
  decide +kernel

theorem props13_2176 : (graphEndpointDecision (level13.getD 2176 dflt) && connCheck (level13.getD 2176 dflt) &&
    !graphPlanarDecision (level13.getD 2176 dflt)) = true := by
  decide +kernel

theorem props13_2177 : (graphEndpointDecision (level13.getD 2177 dflt) && connCheck (level13.getD 2177 dflt) &&
    !graphPlanarDecision (level13.getD 2177 dflt)) = true := by
  decide +kernel

theorem props13_2178 : (graphEndpointDecision (level13.getD 2178 dflt) && connCheck (level13.getD 2178 dflt) &&
    !graphPlanarDecision (level13.getD 2178 dflt)) = true := by
  decide +kernel

theorem props13_2179 : (graphEndpointDecision (level13.getD 2179 dflt) && connCheck (level13.getD 2179 dflt) &&
    !graphPlanarDecision (level13.getD 2179 dflt)) = true := by
  decide +kernel

theorem props13_chunk217 : ∀ i ∈ List.range' 2170 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 2170 ∨ i = 2171 ∨ i = 2172 ∨ i = 2173 ∨ i = 2174 ∨ i = 2175 ∨ i = 2176 ∨ i = 2177 ∨ i = 2178 ∨ i = 2179 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_2170, props13_2171, props13_2172, props13_2173, props13_2174, props13_2175, props13_2176, props13_2177, props13_2178, props13_2179]

end SymPlGH.Paper.Census
