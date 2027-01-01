module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_2230 : (graphEndpointDecision (level13.getD 2230 dflt) && connCheck (level13.getD 2230 dflt) &&
    !graphPlanarDecision (level13.getD 2230 dflt)) = true := by
  decide +kernel

theorem props13_2231 : (graphEndpointDecision (level13.getD 2231 dflt) && connCheck (level13.getD 2231 dflt) &&
    !graphPlanarDecision (level13.getD 2231 dflt)) = true := by
  decide +kernel

theorem props13_2232 : (graphEndpointDecision (level13.getD 2232 dflt) && connCheck (level13.getD 2232 dflt) &&
    !graphPlanarDecision (level13.getD 2232 dflt)) = true := by
  decide +kernel

theorem props13_2233 : (graphEndpointDecision (level13.getD 2233 dflt) && connCheck (level13.getD 2233 dflt) &&
    !graphPlanarDecision (level13.getD 2233 dflt)) = true := by
  decide +kernel

theorem props13_2234 : (graphEndpointDecision (level13.getD 2234 dflt) && connCheck (level13.getD 2234 dflt) &&
    !graphPlanarDecision (level13.getD 2234 dflt)) = true := by
  decide +kernel

theorem props13_2235 : (graphEndpointDecision (level13.getD 2235 dflt) && connCheck (level13.getD 2235 dflt) &&
    !graphPlanarDecision (level13.getD 2235 dflt)) = true := by
  decide +kernel

theorem props13_2236 : (graphEndpointDecision (level13.getD 2236 dflt) && connCheck (level13.getD 2236 dflt) &&
    !graphPlanarDecision (level13.getD 2236 dflt)) = true := by
  decide +kernel

theorem props13_2237 : (graphEndpointDecision (level13.getD 2237 dflt) && connCheck (level13.getD 2237 dflt) &&
    !graphPlanarDecision (level13.getD 2237 dflt)) = true := by
  decide +kernel

theorem props13_2238 : (graphEndpointDecision (level13.getD 2238 dflt) && connCheck (level13.getD 2238 dflt) &&
    !graphPlanarDecision (level13.getD 2238 dflt)) = true := by
  decide +kernel

theorem props13_2239 : (graphEndpointDecision (level13.getD 2239 dflt) && connCheck (level13.getD 2239 dflt) &&
    !graphPlanarDecision (level13.getD 2239 dflt)) = true := by
  decide +kernel

theorem props13_chunk223 : ∀ i ∈ List.range' 2230 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 2230 ∨ i = 2231 ∨ i = 2232 ∨ i = 2233 ∨ i = 2234 ∨ i = 2235 ∨ i = 2236 ∨ i = 2237 ∨ i = 2238 ∨ i = 2239 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_2230, props13_2231, props13_2232, props13_2233, props13_2234, props13_2235, props13_2236, props13_2237, props13_2238, props13_2239]

end SymPlGH.Paper.Census
