module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_1420 : (graphEndpointDecision (level13.getD 1420 dflt) && connCheck (level13.getD 1420 dflt) &&
    !graphPlanarDecision (level13.getD 1420 dflt)) = true := by
  decide +kernel

theorem props13_1421 : (graphEndpointDecision (level13.getD 1421 dflt) && connCheck (level13.getD 1421 dflt) &&
    !graphPlanarDecision (level13.getD 1421 dflt)) = true := by
  decide +kernel

theorem props13_1422 : (graphEndpointDecision (level13.getD 1422 dflt) && connCheck (level13.getD 1422 dflt) &&
    !graphPlanarDecision (level13.getD 1422 dflt)) = true := by
  decide +kernel

theorem props13_1423 : (graphEndpointDecision (level13.getD 1423 dflt) && connCheck (level13.getD 1423 dflt) &&
    !graphPlanarDecision (level13.getD 1423 dflt)) = true := by
  decide +kernel

theorem props13_1424 : (graphEndpointDecision (level13.getD 1424 dflt) && connCheck (level13.getD 1424 dflt) &&
    !graphPlanarDecision (level13.getD 1424 dflt)) = true := by
  decide +kernel

theorem props13_1425 : (graphEndpointDecision (level13.getD 1425 dflt) && connCheck (level13.getD 1425 dflt) &&
    !graphPlanarDecision (level13.getD 1425 dflt)) = true := by
  decide +kernel

theorem props13_1426 : (graphEndpointDecision (level13.getD 1426 dflt) && connCheck (level13.getD 1426 dflt) &&
    !graphPlanarDecision (level13.getD 1426 dflt)) = true := by
  decide +kernel

theorem props13_1427 : (graphEndpointDecision (level13.getD 1427 dflt) && connCheck (level13.getD 1427 dflt) &&
    !graphPlanarDecision (level13.getD 1427 dflt)) = true := by
  decide +kernel

theorem props13_1428 : (graphEndpointDecision (level13.getD 1428 dflt) && connCheck (level13.getD 1428 dflt) &&
    !graphPlanarDecision (level13.getD 1428 dflt)) = true := by
  decide +kernel

theorem props13_1429 : (graphEndpointDecision (level13.getD 1429 dflt) && connCheck (level13.getD 1429 dflt) &&
    !graphPlanarDecision (level13.getD 1429 dflt)) = true := by
  decide +kernel

theorem props13_chunk142 : ∀ i ∈ List.range' 1420 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 1420 ∨ i = 1421 ∨ i = 1422 ∨ i = 1423 ∨ i = 1424 ∨ i = 1425 ∨ i = 1426 ∨ i = 1427 ∨ i = 1428 ∨ i = 1429 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_1420, props13_1421, props13_1422, props13_1423, props13_1424, props13_1425, props13_1426, props13_1427, props13_1428, props13_1429]

end SymPlGH.Paper.Census
