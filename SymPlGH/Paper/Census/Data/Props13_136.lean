module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_1360 : (graphEndpointDecision (level13.getD 1360 dflt) && connCheck (level13.getD 1360 dflt) &&
    !graphPlanarDecision (level13.getD 1360 dflt)) = true := by
  decide +kernel

theorem props13_1361 : (graphEndpointDecision (level13.getD 1361 dflt) && connCheck (level13.getD 1361 dflt) &&
    !graphPlanarDecision (level13.getD 1361 dflt)) = true := by
  decide +kernel

theorem props13_1362 : (graphEndpointDecision (level13.getD 1362 dflt) && connCheck (level13.getD 1362 dflt) &&
    !graphPlanarDecision (level13.getD 1362 dflt)) = true := by
  decide +kernel

theorem props13_1363 : (graphEndpointDecision (level13.getD 1363 dflt) && connCheck (level13.getD 1363 dflt) &&
    !graphPlanarDecision (level13.getD 1363 dflt)) = true := by
  decide +kernel

theorem props13_1364 : (graphEndpointDecision (level13.getD 1364 dflt) && connCheck (level13.getD 1364 dflt) &&
    !graphPlanarDecision (level13.getD 1364 dflt)) = true := by
  decide +kernel

theorem props13_1365 : (graphEndpointDecision (level13.getD 1365 dflt) && connCheck (level13.getD 1365 dflt) &&
    !graphPlanarDecision (level13.getD 1365 dflt)) = true := by
  decide +kernel

theorem props13_1366 : (graphEndpointDecision (level13.getD 1366 dflt) && connCheck (level13.getD 1366 dflt) &&
    !graphPlanarDecision (level13.getD 1366 dflt)) = true := by
  decide +kernel

theorem props13_1367 : (graphEndpointDecision (level13.getD 1367 dflt) && connCheck (level13.getD 1367 dflt) &&
    !graphPlanarDecision (level13.getD 1367 dflt)) = true := by
  decide +kernel

theorem props13_1368 : (graphEndpointDecision (level13.getD 1368 dflt) && connCheck (level13.getD 1368 dflt) &&
    !graphPlanarDecision (level13.getD 1368 dflt)) = true := by
  decide +kernel

theorem props13_1369 : (graphEndpointDecision (level13.getD 1369 dflt) && connCheck (level13.getD 1369 dflt) &&
    !graphPlanarDecision (level13.getD 1369 dflt)) = true := by
  decide +kernel

theorem props13_chunk136 : ∀ i ∈ List.range' 1360 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 1360 ∨ i = 1361 ∨ i = 1362 ∨ i = 1363 ∨ i = 1364 ∨ i = 1365 ∨ i = 1366 ∨ i = 1367 ∨ i = 1368 ∨ i = 1369 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_1360, props13_1361, props13_1362, props13_1363, props13_1364, props13_1365, props13_1366, props13_1367, props13_1368, props13_1369]

end SymPlGH.Paper.Census
