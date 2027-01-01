module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_1500 : (graphEndpointDecision (level13.getD 1500 dflt) && connCheck (level13.getD 1500 dflt) &&
    !graphPlanarDecision (level13.getD 1500 dflt)) = true := by
  decide +kernel

theorem props13_1501 : (graphEndpointDecision (level13.getD 1501 dflt) && connCheck (level13.getD 1501 dflt) &&
    !graphPlanarDecision (level13.getD 1501 dflt)) = true := by
  decide +kernel

theorem props13_1502 : (graphEndpointDecision (level13.getD 1502 dflt) && connCheck (level13.getD 1502 dflt) &&
    !graphPlanarDecision (level13.getD 1502 dflt)) = true := by
  decide +kernel

theorem props13_1503 : (graphEndpointDecision (level13.getD 1503 dflt) && connCheck (level13.getD 1503 dflt) &&
    !graphPlanarDecision (level13.getD 1503 dflt)) = true := by
  decide +kernel

theorem props13_1504 : (graphEndpointDecision (level13.getD 1504 dflt) && connCheck (level13.getD 1504 dflt) &&
    !graphPlanarDecision (level13.getD 1504 dflt)) = true := by
  decide +kernel

theorem props13_1505 : (graphEndpointDecision (level13.getD 1505 dflt) && connCheck (level13.getD 1505 dflt) &&
    !graphPlanarDecision (level13.getD 1505 dflt)) = true := by
  decide +kernel

theorem props13_1506 : (graphEndpointDecision (level13.getD 1506 dflt) && connCheck (level13.getD 1506 dflt) &&
    !graphPlanarDecision (level13.getD 1506 dflt)) = true := by
  decide +kernel

theorem props13_1507 : (graphEndpointDecision (level13.getD 1507 dflt) && connCheck (level13.getD 1507 dflt) &&
    !graphPlanarDecision (level13.getD 1507 dflt)) = true := by
  decide +kernel

theorem props13_1508 : (graphEndpointDecision (level13.getD 1508 dflt) && connCheck (level13.getD 1508 dflt) &&
    !graphPlanarDecision (level13.getD 1508 dflt)) = true := by
  decide +kernel

theorem props13_1509 : (graphEndpointDecision (level13.getD 1509 dflt) && connCheck (level13.getD 1509 dflt) &&
    !graphPlanarDecision (level13.getD 1509 dflt)) = true := by
  decide +kernel

theorem props13_chunk150 : ∀ i ∈ List.range' 1500 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 1500 ∨ i = 1501 ∨ i = 1502 ∨ i = 1503 ∨ i = 1504 ∨ i = 1505 ∨ i = 1506 ∨ i = 1507 ∨ i = 1508 ∨ i = 1509 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_1500, props13_1501, props13_1502, props13_1503, props13_1504, props13_1505, props13_1506, props13_1507, props13_1508, props13_1509]

end SymPlGH.Paper.Census
