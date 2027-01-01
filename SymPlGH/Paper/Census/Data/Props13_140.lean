module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_1400 : (graphEndpointDecision (level13.getD 1400 dflt) && connCheck (level13.getD 1400 dflt) &&
    !graphPlanarDecision (level13.getD 1400 dflt)) = true := by
  decide +kernel

theorem props13_1401 : (graphEndpointDecision (level13.getD 1401 dflt) && connCheck (level13.getD 1401 dflt) &&
    !graphPlanarDecision (level13.getD 1401 dflt)) = true := by
  decide +kernel

theorem props13_1402 : (graphEndpointDecision (level13.getD 1402 dflt) && connCheck (level13.getD 1402 dflt) &&
    !graphPlanarDecision (level13.getD 1402 dflt)) = true := by
  decide +kernel

theorem props13_1403 : (graphEndpointDecision (level13.getD 1403 dflt) && connCheck (level13.getD 1403 dflt) &&
    !graphPlanarDecision (level13.getD 1403 dflt)) = true := by
  decide +kernel

theorem props13_1404 : (graphEndpointDecision (level13.getD 1404 dflt) && connCheck (level13.getD 1404 dflt) &&
    !graphPlanarDecision (level13.getD 1404 dflt)) = true := by
  decide +kernel

theorem props13_1405 : (graphEndpointDecision (level13.getD 1405 dflt) && connCheck (level13.getD 1405 dflt) &&
    !graphPlanarDecision (level13.getD 1405 dflt)) = true := by
  decide +kernel

theorem props13_1406 : (graphEndpointDecision (level13.getD 1406 dflt) && connCheck (level13.getD 1406 dflt) &&
    !graphPlanarDecision (level13.getD 1406 dflt)) = true := by
  decide +kernel

theorem props13_1407 : (graphEndpointDecision (level13.getD 1407 dflt) && connCheck (level13.getD 1407 dflt) &&
    !graphPlanarDecision (level13.getD 1407 dflt)) = true := by
  decide +kernel

theorem props13_1408 : (graphEndpointDecision (level13.getD 1408 dflt) && connCheck (level13.getD 1408 dflt) &&
    !graphPlanarDecision (level13.getD 1408 dflt)) = true := by
  decide +kernel

theorem props13_1409 : (graphEndpointDecision (level13.getD 1409 dflt) && connCheck (level13.getD 1409 dflt) &&
    !graphPlanarDecision (level13.getD 1409 dflt)) = true := by
  decide +kernel

theorem props13_chunk140 : ∀ i ∈ List.range' 1400 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 1400 ∨ i = 1401 ∨ i = 1402 ∨ i = 1403 ∨ i = 1404 ∨ i = 1405 ∨ i = 1406 ∨ i = 1407 ∨ i = 1408 ∨ i = 1409 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_1400, props13_1401, props13_1402, props13_1403, props13_1404, props13_1405, props13_1406, props13_1407, props13_1408, props13_1409]

end SymPlGH.Paper.Census
