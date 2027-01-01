module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_2240 : (graphEndpointDecision (level13.getD 2240 dflt) && connCheck (level13.getD 2240 dflt) &&
    !graphPlanarDecision (level13.getD 2240 dflt)) = true := by
  decide +kernel

theorem props13_2241 : (graphEndpointDecision (level13.getD 2241 dflt) && connCheck (level13.getD 2241 dflt) &&
    !graphPlanarDecision (level13.getD 2241 dflt)) = true := by
  decide +kernel

theorem props13_2242 : (graphEndpointDecision (level13.getD 2242 dflt) && connCheck (level13.getD 2242 dflt) &&
    !graphPlanarDecision (level13.getD 2242 dflt)) = true := by
  decide +kernel

theorem props13_2243 : (graphEndpointDecision (level13.getD 2243 dflt) && connCheck (level13.getD 2243 dflt) &&
    !graphPlanarDecision (level13.getD 2243 dflt)) = true := by
  decide +kernel

theorem props13_2244 : (graphEndpointDecision (level13.getD 2244 dflt) && connCheck (level13.getD 2244 dflt) &&
    !graphPlanarDecision (level13.getD 2244 dflt)) = true := by
  decide +kernel

theorem props13_2245 : (graphEndpointDecision (level13.getD 2245 dflt) && connCheck (level13.getD 2245 dflt) &&
    !graphPlanarDecision (level13.getD 2245 dflt)) = true := by
  decide +kernel

theorem props13_2246 : (graphEndpointDecision (level13.getD 2246 dflt) && connCheck (level13.getD 2246 dflt) &&
    !graphPlanarDecision (level13.getD 2246 dflt)) = true := by
  decide +kernel

theorem props13_2247 : (graphEndpointDecision (level13.getD 2247 dflt) && connCheck (level13.getD 2247 dflt) &&
    !graphPlanarDecision (level13.getD 2247 dflt)) = true := by
  decide +kernel

theorem props13_2248 : (graphEndpointDecision (level13.getD 2248 dflt) && connCheck (level13.getD 2248 dflt) &&
    !graphPlanarDecision (level13.getD 2248 dflt)) = true := by
  decide +kernel

theorem props13_2249 : (graphEndpointDecision (level13.getD 2249 dflt) && connCheck (level13.getD 2249 dflt) &&
    !graphPlanarDecision (level13.getD 2249 dflt)) = true := by
  decide +kernel

theorem props13_chunk224 : ∀ i ∈ List.range' 2240 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 2240 ∨ i = 2241 ∨ i = 2242 ∨ i = 2243 ∨ i = 2244 ∨ i = 2245 ∨ i = 2246 ∨ i = 2247 ∨ i = 2248 ∨ i = 2249 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_2240, props13_2241, props13_2242, props13_2243, props13_2244, props13_2245, props13_2246, props13_2247, props13_2248, props13_2249]

end SymPlGH.Paper.Census
