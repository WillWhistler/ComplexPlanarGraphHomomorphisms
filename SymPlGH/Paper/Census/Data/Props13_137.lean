module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_1370 : (graphEndpointDecision (level13.getD 1370 dflt) && connCheck (level13.getD 1370 dflt) &&
    !graphPlanarDecision (level13.getD 1370 dflt)) = true := by
  decide +kernel

theorem props13_1371 : (graphEndpointDecision (level13.getD 1371 dflt) && connCheck (level13.getD 1371 dflt) &&
    !graphPlanarDecision (level13.getD 1371 dflt)) = true := by
  decide +kernel

theorem props13_1372 : (graphEndpointDecision (level13.getD 1372 dflt) && connCheck (level13.getD 1372 dflt) &&
    !graphPlanarDecision (level13.getD 1372 dflt)) = true := by
  decide +kernel

theorem props13_1373 : (graphEndpointDecision (level13.getD 1373 dflt) && connCheck (level13.getD 1373 dflt) &&
    !graphPlanarDecision (level13.getD 1373 dflt)) = true := by
  decide +kernel

theorem props13_1374 : (graphEndpointDecision (level13.getD 1374 dflt) && connCheck (level13.getD 1374 dflt) &&
    !graphPlanarDecision (level13.getD 1374 dflt)) = true := by
  decide +kernel

theorem props13_1375 : (graphEndpointDecision (level13.getD 1375 dflt) && connCheck (level13.getD 1375 dflt) &&
    !graphPlanarDecision (level13.getD 1375 dflt)) = true := by
  decide +kernel

theorem props13_1376 : (graphEndpointDecision (level13.getD 1376 dflt) && connCheck (level13.getD 1376 dflt) &&
    !graphPlanarDecision (level13.getD 1376 dflt)) = true := by
  decide +kernel

theorem props13_1377 : (graphEndpointDecision (level13.getD 1377 dflt) && connCheck (level13.getD 1377 dflt) &&
    !graphPlanarDecision (level13.getD 1377 dflt)) = true := by
  decide +kernel

theorem props13_1378 : (graphEndpointDecision (level13.getD 1378 dflt) && connCheck (level13.getD 1378 dflt) &&
    !graphPlanarDecision (level13.getD 1378 dflt)) = true := by
  decide +kernel

theorem props13_1379 : (graphEndpointDecision (level13.getD 1379 dflt) && connCheck (level13.getD 1379 dflt) &&
    !graphPlanarDecision (level13.getD 1379 dflt)) = true := by
  decide +kernel

theorem props13_chunk137 : ∀ i ∈ List.range' 1370 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 1370 ∨ i = 1371 ∨ i = 1372 ∨ i = 1373 ∨ i = 1374 ∨ i = 1375 ∨ i = 1376 ∨ i = 1377 ∨ i = 1378 ∨ i = 1379 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_1370, props13_1371, props13_1372, props13_1373, props13_1374, props13_1375, props13_1376, props13_1377, props13_1378, props13_1379]

end SymPlGH.Paper.Census
