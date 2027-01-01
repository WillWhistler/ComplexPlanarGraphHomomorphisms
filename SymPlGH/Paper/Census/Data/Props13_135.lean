module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_1350 : (graphEndpointDecision (level13.getD 1350 dflt) && connCheck (level13.getD 1350 dflt) &&
    !graphPlanarDecision (level13.getD 1350 dflt)) = true := by
  decide +kernel

theorem props13_1351 : (graphEndpointDecision (level13.getD 1351 dflt) && connCheck (level13.getD 1351 dflt) &&
    !graphPlanarDecision (level13.getD 1351 dflt)) = true := by
  decide +kernel

theorem props13_1352 : (graphEndpointDecision (level13.getD 1352 dflt) && connCheck (level13.getD 1352 dflt) &&
    !graphPlanarDecision (level13.getD 1352 dflt)) = true := by
  decide +kernel

theorem props13_1353 : (graphEndpointDecision (level13.getD 1353 dflt) && connCheck (level13.getD 1353 dflt) &&
    !graphPlanarDecision (level13.getD 1353 dflt)) = true := by
  decide +kernel

theorem props13_1354 : (graphEndpointDecision (level13.getD 1354 dflt) && connCheck (level13.getD 1354 dflt) &&
    !graphPlanarDecision (level13.getD 1354 dflt)) = true := by
  decide +kernel

theorem props13_1355 : (graphEndpointDecision (level13.getD 1355 dflt) && connCheck (level13.getD 1355 dflt) &&
    !graphPlanarDecision (level13.getD 1355 dflt)) = true := by
  decide +kernel

theorem props13_1356 : (graphEndpointDecision (level13.getD 1356 dflt) && connCheck (level13.getD 1356 dflt) &&
    !graphPlanarDecision (level13.getD 1356 dflt)) = true := by
  decide +kernel

theorem props13_1357 : (graphEndpointDecision (level13.getD 1357 dflt) && connCheck (level13.getD 1357 dflt) &&
    !graphPlanarDecision (level13.getD 1357 dflt)) = true := by
  decide +kernel

theorem props13_1358 : (graphEndpointDecision (level13.getD 1358 dflt) && connCheck (level13.getD 1358 dflt) &&
    !graphPlanarDecision (level13.getD 1358 dflt)) = true := by
  decide +kernel

theorem props13_1359 : (graphEndpointDecision (level13.getD 1359 dflt) && connCheck (level13.getD 1359 dflt) &&
    !graphPlanarDecision (level13.getD 1359 dflt)) = true := by
  decide +kernel

theorem props13_chunk135 : ∀ i ∈ List.range' 1350 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 1350 ∨ i = 1351 ∨ i = 1352 ∨ i = 1353 ∨ i = 1354 ∨ i = 1355 ∨ i = 1356 ∨ i = 1357 ∨ i = 1358 ∨ i = 1359 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_1350, props13_1351, props13_1352, props13_1353, props13_1354, props13_1355, props13_1356, props13_1357, props13_1358, props13_1359]

end SymPlGH.Paper.Census
