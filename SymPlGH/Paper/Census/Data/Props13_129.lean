module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_1290 : (graphEndpointDecision (level13.getD 1290 dflt) && connCheck (level13.getD 1290 dflt) &&
    !graphPlanarDecision (level13.getD 1290 dflt)) = true := by
  decide +kernel

theorem props13_1291 : (graphEndpointDecision (level13.getD 1291 dflt) && connCheck (level13.getD 1291 dflt) &&
    !graphPlanarDecision (level13.getD 1291 dflt)) = true := by
  decide +kernel

theorem props13_1292 : (graphEndpointDecision (level13.getD 1292 dflt) && connCheck (level13.getD 1292 dflt) &&
    !graphPlanarDecision (level13.getD 1292 dflt)) = true := by
  decide +kernel

theorem props13_1293 : (graphEndpointDecision (level13.getD 1293 dflt) && connCheck (level13.getD 1293 dflt) &&
    !graphPlanarDecision (level13.getD 1293 dflt)) = true := by
  decide +kernel

theorem props13_1294 : (graphEndpointDecision (level13.getD 1294 dflt) && connCheck (level13.getD 1294 dflt) &&
    !graphPlanarDecision (level13.getD 1294 dflt)) = true := by
  decide +kernel

theorem props13_1295 : (graphEndpointDecision (level13.getD 1295 dflt) && connCheck (level13.getD 1295 dflt) &&
    !graphPlanarDecision (level13.getD 1295 dflt)) = true := by
  decide +kernel

theorem props13_1296 : (graphEndpointDecision (level13.getD 1296 dflt) && connCheck (level13.getD 1296 dflt) &&
    !graphPlanarDecision (level13.getD 1296 dflt)) = true := by
  decide +kernel

theorem props13_1297 : (graphEndpointDecision (level13.getD 1297 dflt) && connCheck (level13.getD 1297 dflt) &&
    !graphPlanarDecision (level13.getD 1297 dflt)) = true := by
  decide +kernel

theorem props13_1298 : (graphEndpointDecision (level13.getD 1298 dflt) && connCheck (level13.getD 1298 dflt) &&
    !graphPlanarDecision (level13.getD 1298 dflt)) = true := by
  decide +kernel

theorem props13_1299 : (graphEndpointDecision (level13.getD 1299 dflt) && connCheck (level13.getD 1299 dflt) &&
    !graphPlanarDecision (level13.getD 1299 dflt)) = true := by
  decide +kernel

theorem props13_chunk129 : ∀ i ∈ List.range' 1290 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 1290 ∨ i = 1291 ∨ i = 1292 ∨ i = 1293 ∨ i = 1294 ∨ i = 1295 ∨ i = 1296 ∨ i = 1297 ∨ i = 1298 ∨ i = 1299 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_1290, props13_1291, props13_1292, props13_1293, props13_1294, props13_1295, props13_1296, props13_1297, props13_1298, props13_1299]

end SymPlGH.Paper.Census
