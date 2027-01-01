module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_1380 : (graphEndpointDecision (level13.getD 1380 dflt) && connCheck (level13.getD 1380 dflt) &&
    !graphPlanarDecision (level13.getD 1380 dflt)) = true := by
  decide +kernel

theorem props13_1381 : (graphEndpointDecision (level13.getD 1381 dflt) && connCheck (level13.getD 1381 dflt) &&
    !graphPlanarDecision (level13.getD 1381 dflt)) = true := by
  decide +kernel

theorem props13_1382 : (graphEndpointDecision (level13.getD 1382 dflt) && connCheck (level13.getD 1382 dflt) &&
    !graphPlanarDecision (level13.getD 1382 dflt)) = true := by
  decide +kernel

theorem props13_1383 : (graphEndpointDecision (level13.getD 1383 dflt) && connCheck (level13.getD 1383 dflt) &&
    !graphPlanarDecision (level13.getD 1383 dflt)) = true := by
  decide +kernel

theorem props13_1384 : (graphEndpointDecision (level13.getD 1384 dflt) && connCheck (level13.getD 1384 dflt) &&
    !graphPlanarDecision (level13.getD 1384 dflt)) = true := by
  decide +kernel

theorem props13_1385 : (graphEndpointDecision (level13.getD 1385 dflt) && connCheck (level13.getD 1385 dflt) &&
    !graphPlanarDecision (level13.getD 1385 dflt)) = true := by
  decide +kernel

theorem props13_1386 : (graphEndpointDecision (level13.getD 1386 dflt) && connCheck (level13.getD 1386 dflt) &&
    !graphPlanarDecision (level13.getD 1386 dflt)) = true := by
  decide +kernel

theorem props13_1387 : (graphEndpointDecision (level13.getD 1387 dflt) && connCheck (level13.getD 1387 dflt) &&
    !graphPlanarDecision (level13.getD 1387 dflt)) = true := by
  decide +kernel

theorem props13_1388 : (graphEndpointDecision (level13.getD 1388 dflt) && connCheck (level13.getD 1388 dflt) &&
    !graphPlanarDecision (level13.getD 1388 dflt)) = true := by
  decide +kernel

theorem props13_1389 : (graphEndpointDecision (level13.getD 1389 dflt) && connCheck (level13.getD 1389 dflt) &&
    !graphPlanarDecision (level13.getD 1389 dflt)) = true := by
  decide +kernel

theorem props13_chunk138 : ∀ i ∈ List.range' 1380 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 1380 ∨ i = 1381 ∨ i = 1382 ∨ i = 1383 ∨ i = 1384 ∨ i = 1385 ∨ i = 1386 ∨ i = 1387 ∨ i = 1388 ∨ i = 1389 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_1380, props13_1381, props13_1382, props13_1383, props13_1384, props13_1385, props13_1386, props13_1387, props13_1388, props13_1389]

end SymPlGH.Paper.Census
