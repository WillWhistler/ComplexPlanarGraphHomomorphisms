module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_1460 : (graphEndpointDecision (level13.getD 1460 dflt) && connCheck (level13.getD 1460 dflt) &&
    !graphPlanarDecision (level13.getD 1460 dflt)) = true := by
  decide +kernel

theorem props13_1461 : (graphEndpointDecision (level13.getD 1461 dflt) && connCheck (level13.getD 1461 dflt) &&
    !graphPlanarDecision (level13.getD 1461 dflt)) = true := by
  decide +kernel

theorem props13_1462 : (graphEndpointDecision (level13.getD 1462 dflt) && connCheck (level13.getD 1462 dflt) &&
    !graphPlanarDecision (level13.getD 1462 dflt)) = true := by
  decide +kernel

theorem props13_1463 : (graphEndpointDecision (level13.getD 1463 dflt) && connCheck (level13.getD 1463 dflt) &&
    !graphPlanarDecision (level13.getD 1463 dflt)) = true := by
  decide +kernel

theorem props13_1464 : (graphEndpointDecision (level13.getD 1464 dflt) && connCheck (level13.getD 1464 dflt) &&
    !graphPlanarDecision (level13.getD 1464 dflt)) = true := by
  decide +kernel

theorem props13_1465 : (graphEndpointDecision (level13.getD 1465 dflt) && connCheck (level13.getD 1465 dflt) &&
    !graphPlanarDecision (level13.getD 1465 dflt)) = true := by
  decide +kernel

theorem props13_1466 : (graphEndpointDecision (level13.getD 1466 dflt) && connCheck (level13.getD 1466 dflt) &&
    !graphPlanarDecision (level13.getD 1466 dflt)) = true := by
  decide +kernel

theorem props13_1467 : (graphEndpointDecision (level13.getD 1467 dflt) && connCheck (level13.getD 1467 dflt) &&
    !graphPlanarDecision (level13.getD 1467 dflt)) = true := by
  decide +kernel

theorem props13_1468 : (graphEndpointDecision (level13.getD 1468 dflt) && connCheck (level13.getD 1468 dflt) &&
    !graphPlanarDecision (level13.getD 1468 dflt)) = true := by
  decide +kernel

theorem props13_1469 : (graphEndpointDecision (level13.getD 1469 dflt) && connCheck (level13.getD 1469 dflt) &&
    !graphPlanarDecision (level13.getD 1469 dflt)) = true := by
  decide +kernel

theorem props13_chunk146 : ∀ i ∈ List.range' 1460 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 1460 ∨ i = 1461 ∨ i = 1462 ∨ i = 1463 ∨ i = 1464 ∨ i = 1465 ∨ i = 1466 ∨ i = 1467 ∨ i = 1468 ∨ i = 1469 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_1460, props13_1461, props13_1462, props13_1463, props13_1464, props13_1465, props13_1466, props13_1467, props13_1468, props13_1469]

end SymPlGH.Paper.Census
