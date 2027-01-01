module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_1390 : (graphEndpointDecision (level13.getD 1390 dflt) && connCheck (level13.getD 1390 dflt) &&
    !graphPlanarDecision (level13.getD 1390 dflt)) = true := by
  decide +kernel

theorem props13_1391 : (graphEndpointDecision (level13.getD 1391 dflt) && connCheck (level13.getD 1391 dflt) &&
    !graphPlanarDecision (level13.getD 1391 dflt)) = true := by
  decide +kernel

theorem props13_1392 : (graphEndpointDecision (level13.getD 1392 dflt) && connCheck (level13.getD 1392 dflt) &&
    !graphPlanarDecision (level13.getD 1392 dflt)) = true := by
  decide +kernel

theorem props13_1393 : (graphEndpointDecision (level13.getD 1393 dflt) && connCheck (level13.getD 1393 dflt) &&
    !graphPlanarDecision (level13.getD 1393 dflt)) = true := by
  decide +kernel

theorem props13_1394 : (graphEndpointDecision (level13.getD 1394 dflt) && connCheck (level13.getD 1394 dflt) &&
    !graphPlanarDecision (level13.getD 1394 dflt)) = true := by
  decide +kernel

theorem props13_1395 : (graphEndpointDecision (level13.getD 1395 dflt) && connCheck (level13.getD 1395 dflt) &&
    !graphPlanarDecision (level13.getD 1395 dflt)) = true := by
  decide +kernel

theorem props13_1396 : (graphEndpointDecision (level13.getD 1396 dflt) && connCheck (level13.getD 1396 dflt) &&
    !graphPlanarDecision (level13.getD 1396 dflt)) = true := by
  decide +kernel

theorem props13_1397 : (graphEndpointDecision (level13.getD 1397 dflt) && connCheck (level13.getD 1397 dflt) &&
    !graphPlanarDecision (level13.getD 1397 dflt)) = true := by
  decide +kernel

theorem props13_1398 : (graphEndpointDecision (level13.getD 1398 dflt) && connCheck (level13.getD 1398 dflt) &&
    !graphPlanarDecision (level13.getD 1398 dflt)) = true := by
  decide +kernel

theorem props13_1399 : (graphEndpointDecision (level13.getD 1399 dflt) && connCheck (level13.getD 1399 dflt) &&
    !graphPlanarDecision (level13.getD 1399 dflt)) = true := by
  decide +kernel

theorem props13_chunk139 : ∀ i ∈ List.range' 1390 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 1390 ∨ i = 1391 ∨ i = 1392 ∨ i = 1393 ∨ i = 1394 ∨ i = 1395 ∨ i = 1396 ∨ i = 1397 ∨ i = 1398 ∨ i = 1399 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_1390, props13_1391, props13_1392, props13_1393, props13_1394, props13_1395, props13_1396, props13_1397, props13_1398, props13_1399]

end SymPlGH.Paper.Census
