module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_1510 : (graphEndpointDecision (level13.getD 1510 dflt) && connCheck (level13.getD 1510 dflt) &&
    !graphPlanarDecision (level13.getD 1510 dflt)) = true := by
  decide +kernel

theorem props13_1511 : (graphEndpointDecision (level13.getD 1511 dflt) && connCheck (level13.getD 1511 dflt) &&
    !graphPlanarDecision (level13.getD 1511 dflt)) = true := by
  decide +kernel

theorem props13_1512 : (graphEndpointDecision (level13.getD 1512 dflt) && connCheck (level13.getD 1512 dflt) &&
    !graphPlanarDecision (level13.getD 1512 dflt)) = true := by
  decide +kernel

theorem props13_1513 : (graphEndpointDecision (level13.getD 1513 dflt) && connCheck (level13.getD 1513 dflt) &&
    !graphPlanarDecision (level13.getD 1513 dflt)) = true := by
  decide +kernel

theorem props13_1514 : (graphEndpointDecision (level13.getD 1514 dflt) && connCheck (level13.getD 1514 dflt) &&
    !graphPlanarDecision (level13.getD 1514 dflt)) = true := by
  decide +kernel

theorem props13_1515 : (graphEndpointDecision (level13.getD 1515 dflt) && connCheck (level13.getD 1515 dflt) &&
    !graphPlanarDecision (level13.getD 1515 dflt)) = true := by
  decide +kernel

theorem props13_1516 : (graphEndpointDecision (level13.getD 1516 dflt) && connCheck (level13.getD 1516 dflt) &&
    !graphPlanarDecision (level13.getD 1516 dflt)) = true := by
  decide +kernel

theorem props13_1517 : (graphEndpointDecision (level13.getD 1517 dflt) && connCheck (level13.getD 1517 dflt) &&
    !graphPlanarDecision (level13.getD 1517 dflt)) = true := by
  decide +kernel

theorem props13_1518 : (graphEndpointDecision (level13.getD 1518 dflt) && connCheck (level13.getD 1518 dflt) &&
    !graphPlanarDecision (level13.getD 1518 dflt)) = true := by
  decide +kernel

theorem props13_1519 : (graphEndpointDecision (level13.getD 1519 dflt) && connCheck (level13.getD 1519 dflt) &&
    !graphPlanarDecision (level13.getD 1519 dflt)) = true := by
  decide +kernel

theorem props13_chunk151 : ∀ i ∈ List.range' 1510 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 1510 ∨ i = 1511 ∨ i = 1512 ∨ i = 1513 ∨ i = 1514 ∨ i = 1515 ∨ i = 1516 ∨ i = 1517 ∨ i = 1518 ∨ i = 1519 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_1510, props13_1511, props13_1512, props13_1513, props13_1514, props13_1515, props13_1516, props13_1517, props13_1518, props13_1519]

end SymPlGH.Paper.Census
