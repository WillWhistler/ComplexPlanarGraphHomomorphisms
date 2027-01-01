module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_1340 : (graphEndpointDecision (level13.getD 1340 dflt) && connCheck (level13.getD 1340 dflt) &&
    !graphPlanarDecision (level13.getD 1340 dflt)) = true := by
  decide +kernel

theorem props13_1341 : (graphEndpointDecision (level13.getD 1341 dflt) && connCheck (level13.getD 1341 dflt) &&
    !graphPlanarDecision (level13.getD 1341 dflt)) = true := by
  decide +kernel

theorem props13_1342 : (graphEndpointDecision (level13.getD 1342 dflt) && connCheck (level13.getD 1342 dflt) &&
    !graphPlanarDecision (level13.getD 1342 dflt)) = true := by
  decide +kernel

theorem props13_1343 : (graphEndpointDecision (level13.getD 1343 dflt) && connCheck (level13.getD 1343 dflt) &&
    !graphPlanarDecision (level13.getD 1343 dflt)) = true := by
  decide +kernel

theorem props13_1344 : (graphEndpointDecision (level13.getD 1344 dflt) && connCheck (level13.getD 1344 dflt) &&
    !graphPlanarDecision (level13.getD 1344 dflt)) = true := by
  decide +kernel

theorem props13_1345 : (graphEndpointDecision (level13.getD 1345 dflt) && connCheck (level13.getD 1345 dflt) &&
    !graphPlanarDecision (level13.getD 1345 dflt)) = true := by
  decide +kernel

theorem props13_1346 : (graphEndpointDecision (level13.getD 1346 dflt) && connCheck (level13.getD 1346 dflt) &&
    !graphPlanarDecision (level13.getD 1346 dflt)) = true := by
  decide +kernel

theorem props13_1347 : (graphEndpointDecision (level13.getD 1347 dflt) && connCheck (level13.getD 1347 dflt) &&
    !graphPlanarDecision (level13.getD 1347 dflt)) = true := by
  decide +kernel

theorem props13_1348 : (graphEndpointDecision (level13.getD 1348 dflt) && connCheck (level13.getD 1348 dflt) &&
    !graphPlanarDecision (level13.getD 1348 dflt)) = true := by
  decide +kernel

theorem props13_1349 : (graphEndpointDecision (level13.getD 1349 dflt) && connCheck (level13.getD 1349 dflt) &&
    !graphPlanarDecision (level13.getD 1349 dflt)) = true := by
  decide +kernel

theorem props13_chunk134 : ∀ i ∈ List.range' 1340 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 1340 ∨ i = 1341 ∨ i = 1342 ∨ i = 1343 ∨ i = 1344 ∨ i = 1345 ∨ i = 1346 ∨ i = 1347 ∨ i = 1348 ∨ i = 1349 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_1340, props13_1341, props13_1342, props13_1343, props13_1344, props13_1345, props13_1346, props13_1347, props13_1348, props13_1349]

end SymPlGH.Paper.Census
