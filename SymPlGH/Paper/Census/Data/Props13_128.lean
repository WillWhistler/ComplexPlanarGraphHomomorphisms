module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_1280 : (graphEndpointDecision (level13.getD 1280 dflt) && connCheck (level13.getD 1280 dflt) &&
    !graphPlanarDecision (level13.getD 1280 dflt)) = true := by
  decide +kernel

theorem props13_1281 : (graphEndpointDecision (level13.getD 1281 dflt) && connCheck (level13.getD 1281 dflt) &&
    !graphPlanarDecision (level13.getD 1281 dflt)) = true := by
  decide +kernel

theorem props13_1282 : (graphEndpointDecision (level13.getD 1282 dflt) && connCheck (level13.getD 1282 dflt) &&
    !graphPlanarDecision (level13.getD 1282 dflt)) = true := by
  decide +kernel

theorem props13_1283 : (graphEndpointDecision (level13.getD 1283 dflt) && connCheck (level13.getD 1283 dflt) &&
    !graphPlanarDecision (level13.getD 1283 dflt)) = true := by
  decide +kernel

theorem props13_1284 : (graphEndpointDecision (level13.getD 1284 dflt) && connCheck (level13.getD 1284 dflt) &&
    !graphPlanarDecision (level13.getD 1284 dflt)) = true := by
  decide +kernel

theorem props13_1285 : (graphEndpointDecision (level13.getD 1285 dflt) && connCheck (level13.getD 1285 dflt) &&
    !graphPlanarDecision (level13.getD 1285 dflt)) = true := by
  decide +kernel

theorem props13_1286 : (graphEndpointDecision (level13.getD 1286 dflt) && connCheck (level13.getD 1286 dflt) &&
    !graphPlanarDecision (level13.getD 1286 dflt)) = true := by
  decide +kernel

theorem props13_1287 : (graphEndpointDecision (level13.getD 1287 dflt) && connCheck (level13.getD 1287 dflt) &&
    !graphPlanarDecision (level13.getD 1287 dflt)) = true := by
  decide +kernel

theorem props13_1288 : (graphEndpointDecision (level13.getD 1288 dflt) && connCheck (level13.getD 1288 dflt) &&
    !graphPlanarDecision (level13.getD 1288 dflt)) = true := by
  decide +kernel

theorem props13_1289 : (graphEndpointDecision (level13.getD 1289 dflt) && connCheck (level13.getD 1289 dflt) &&
    !graphPlanarDecision (level13.getD 1289 dflt)) = true := by
  decide +kernel

theorem props13_chunk128 : ∀ i ∈ List.range' 1280 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 1280 ∨ i = 1281 ∨ i = 1282 ∨ i = 1283 ∨ i = 1284 ∨ i = 1285 ∨ i = 1286 ∨ i = 1287 ∨ i = 1288 ∨ i = 1289 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_1280, props13_1281, props13_1282, props13_1283, props13_1284, props13_1285, props13_1286, props13_1287, props13_1288, props13_1289]

end SymPlGH.Paper.Census
