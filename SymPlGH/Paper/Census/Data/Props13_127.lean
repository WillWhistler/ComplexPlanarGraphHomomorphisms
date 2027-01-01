module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_1270 : (graphEndpointDecision (level13.getD 1270 dflt) && connCheck (level13.getD 1270 dflt) &&
    !graphPlanarDecision (level13.getD 1270 dflt)) = true := by
  decide +kernel

theorem props13_1271 : (graphEndpointDecision (level13.getD 1271 dflt) && connCheck (level13.getD 1271 dflt) &&
    !graphPlanarDecision (level13.getD 1271 dflt)) = true := by
  decide +kernel

theorem props13_1272 : (graphEndpointDecision (level13.getD 1272 dflt) && connCheck (level13.getD 1272 dflt) &&
    !graphPlanarDecision (level13.getD 1272 dflt)) = true := by
  decide +kernel

theorem props13_1273 : (graphEndpointDecision (level13.getD 1273 dflt) && connCheck (level13.getD 1273 dflt) &&
    !graphPlanarDecision (level13.getD 1273 dflt)) = true := by
  decide +kernel

theorem props13_1274 : (graphEndpointDecision (level13.getD 1274 dflt) && connCheck (level13.getD 1274 dflt) &&
    !graphPlanarDecision (level13.getD 1274 dflt)) = true := by
  decide +kernel

theorem props13_1275 : (graphEndpointDecision (level13.getD 1275 dflt) && connCheck (level13.getD 1275 dflt) &&
    !graphPlanarDecision (level13.getD 1275 dflt)) = true := by
  decide +kernel

theorem props13_1276 : (graphEndpointDecision (level13.getD 1276 dflt) && connCheck (level13.getD 1276 dflt) &&
    !graphPlanarDecision (level13.getD 1276 dflt)) = true := by
  decide +kernel

theorem props13_1277 : (graphEndpointDecision (level13.getD 1277 dflt) && connCheck (level13.getD 1277 dflt) &&
    !graphPlanarDecision (level13.getD 1277 dflt)) = true := by
  decide +kernel

theorem props13_1278 : (graphEndpointDecision (level13.getD 1278 dflt) && connCheck (level13.getD 1278 dflt) &&
    !graphPlanarDecision (level13.getD 1278 dflt)) = true := by
  decide +kernel

theorem props13_1279 : (graphEndpointDecision (level13.getD 1279 dflt) && connCheck (level13.getD 1279 dflt) &&
    !graphPlanarDecision (level13.getD 1279 dflt)) = true := by
  decide +kernel

theorem props13_chunk127 : ∀ i ∈ List.range' 1270 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 1270 ∨ i = 1271 ∨ i = 1272 ∨ i = 1273 ∨ i = 1274 ∨ i = 1275 ∨ i = 1276 ∨ i = 1277 ∨ i = 1278 ∨ i = 1279 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_1270, props13_1271, props13_1272, props13_1273, props13_1274, props13_1275, props13_1276, props13_1277, props13_1278, props13_1279]

end SymPlGH.Paper.Census
