module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_1530 : (graphEndpointDecision (level13.getD 1530 dflt) && connCheck (level13.getD 1530 dflt) &&
    !graphPlanarDecision (level13.getD 1530 dflt)) = true := by
  decide +kernel

theorem props13_1531 : (graphEndpointDecision (level13.getD 1531 dflt) && connCheck (level13.getD 1531 dflt) &&
    !graphPlanarDecision (level13.getD 1531 dflt)) = true := by
  decide +kernel

theorem props13_1532 : (graphEndpointDecision (level13.getD 1532 dflt) && connCheck (level13.getD 1532 dflt) &&
    !graphPlanarDecision (level13.getD 1532 dflt)) = true := by
  decide +kernel

theorem props13_1533 : (graphEndpointDecision (level13.getD 1533 dflt) && connCheck (level13.getD 1533 dflt) &&
    !graphPlanarDecision (level13.getD 1533 dflt)) = true := by
  decide +kernel

theorem props13_1534 : (graphEndpointDecision (level13.getD 1534 dflt) && connCheck (level13.getD 1534 dflt) &&
    !graphPlanarDecision (level13.getD 1534 dflt)) = true := by
  decide +kernel

theorem props13_1535 : (graphEndpointDecision (level13.getD 1535 dflt) && connCheck (level13.getD 1535 dflt) &&
    !graphPlanarDecision (level13.getD 1535 dflt)) = true := by
  decide +kernel

theorem props13_1536 : (graphEndpointDecision (level13.getD 1536 dflt) && connCheck (level13.getD 1536 dflt) &&
    !graphPlanarDecision (level13.getD 1536 dflt)) = true := by
  decide +kernel

theorem props13_1537 : (graphEndpointDecision (level13.getD 1537 dflt) && connCheck (level13.getD 1537 dflt) &&
    !graphPlanarDecision (level13.getD 1537 dflt)) = true := by
  decide +kernel

theorem props13_1538 : (graphEndpointDecision (level13.getD 1538 dflt) && connCheck (level13.getD 1538 dflt) &&
    !graphPlanarDecision (level13.getD 1538 dflt)) = true := by
  decide +kernel

theorem props13_1539 : (graphEndpointDecision (level13.getD 1539 dflt) && connCheck (level13.getD 1539 dflt) &&
    !graphPlanarDecision (level13.getD 1539 dflt)) = true := by
  decide +kernel

theorem props13_chunk153 : ∀ i ∈ List.range' 1530 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 1530 ∨ i = 1531 ∨ i = 1532 ∨ i = 1533 ∨ i = 1534 ∨ i = 1535 ∨ i = 1536 ∨ i = 1537 ∨ i = 1538 ∨ i = 1539 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_1530, props13_1531, props13_1532, props13_1533, props13_1534, props13_1535, props13_1536, props13_1537, props13_1538, props13_1539]

end SymPlGH.Paper.Census
