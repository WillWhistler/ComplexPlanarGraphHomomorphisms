module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_1410 : (graphEndpointDecision (level13.getD 1410 dflt) && connCheck (level13.getD 1410 dflt) &&
    !graphPlanarDecision (level13.getD 1410 dflt)) = true := by
  decide +kernel

theorem props13_1411 : (graphEndpointDecision (level13.getD 1411 dflt) && connCheck (level13.getD 1411 dflt) &&
    !graphPlanarDecision (level13.getD 1411 dflt)) = true := by
  decide +kernel

theorem props13_1412 : (graphEndpointDecision (level13.getD 1412 dflt) && connCheck (level13.getD 1412 dflt) &&
    !graphPlanarDecision (level13.getD 1412 dflt)) = true := by
  decide +kernel

theorem props13_1413 : (graphEndpointDecision (level13.getD 1413 dflt) && connCheck (level13.getD 1413 dflt) &&
    !graphPlanarDecision (level13.getD 1413 dflt)) = true := by
  decide +kernel

theorem props13_1414 : (graphEndpointDecision (level13.getD 1414 dflt) && connCheck (level13.getD 1414 dflt) &&
    !graphPlanarDecision (level13.getD 1414 dflt)) = true := by
  decide +kernel

theorem props13_1415 : (graphEndpointDecision (level13.getD 1415 dflt) && connCheck (level13.getD 1415 dflt) &&
    !graphPlanarDecision (level13.getD 1415 dflt)) = true := by
  decide +kernel

theorem props13_1416 : (graphEndpointDecision (level13.getD 1416 dflt) && connCheck (level13.getD 1416 dflt) &&
    !graphPlanarDecision (level13.getD 1416 dflt)) = true := by
  decide +kernel

theorem props13_1417 : (graphEndpointDecision (level13.getD 1417 dflt) && connCheck (level13.getD 1417 dflt) &&
    !graphPlanarDecision (level13.getD 1417 dflt)) = true := by
  decide +kernel

theorem props13_1418 : (graphEndpointDecision (level13.getD 1418 dflt) && connCheck (level13.getD 1418 dflt) &&
    !graphPlanarDecision (level13.getD 1418 dflt)) = true := by
  decide +kernel

theorem props13_1419 : (graphEndpointDecision (level13.getD 1419 dflt) && connCheck (level13.getD 1419 dflt) &&
    !graphPlanarDecision (level13.getD 1419 dflt)) = true := by
  decide +kernel

theorem props13_chunk141 : ∀ i ∈ List.range' 1410 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 1410 ∨ i = 1411 ∨ i = 1412 ∨ i = 1413 ∨ i = 1414 ∨ i = 1415 ∨ i = 1416 ∨ i = 1417 ∨ i = 1418 ∨ i = 1419 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_1410, props13_1411, props13_1412, props13_1413, props13_1414, props13_1415, props13_1416, props13_1417, props13_1418, props13_1419]

end SymPlGH.Paper.Census
