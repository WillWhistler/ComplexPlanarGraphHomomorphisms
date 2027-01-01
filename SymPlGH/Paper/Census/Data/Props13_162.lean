module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_1620 : (graphEndpointDecision (level13.getD 1620 dflt) && connCheck (level13.getD 1620 dflt) &&
    !graphPlanarDecision (level13.getD 1620 dflt)) = true := by
  decide +kernel

theorem props13_1621 : (graphEndpointDecision (level13.getD 1621 dflt) && connCheck (level13.getD 1621 dflt) &&
    !graphPlanarDecision (level13.getD 1621 dflt)) = true := by
  decide +kernel

theorem props13_1622 : (graphEndpointDecision (level13.getD 1622 dflt) && connCheck (level13.getD 1622 dflt) &&
    !graphPlanarDecision (level13.getD 1622 dflt)) = true := by
  decide +kernel

theorem props13_1623 : (graphEndpointDecision (level13.getD 1623 dflt) && connCheck (level13.getD 1623 dflt) &&
    !graphPlanarDecision (level13.getD 1623 dflt)) = true := by
  decide +kernel

theorem props13_1624 : (graphEndpointDecision (level13.getD 1624 dflt) && connCheck (level13.getD 1624 dflt) &&
    !graphPlanarDecision (level13.getD 1624 dflt)) = true := by
  decide +kernel

theorem props13_1625 : (graphEndpointDecision (level13.getD 1625 dflt) && connCheck (level13.getD 1625 dflt) &&
    !graphPlanarDecision (level13.getD 1625 dflt)) = true := by
  decide +kernel

theorem props13_1626 : (graphEndpointDecision (level13.getD 1626 dflt) && connCheck (level13.getD 1626 dflt) &&
    !graphPlanarDecision (level13.getD 1626 dflt)) = true := by
  decide +kernel

theorem props13_1627 : (graphEndpointDecision (level13.getD 1627 dflt) && connCheck (level13.getD 1627 dflt) &&
    !graphPlanarDecision (level13.getD 1627 dflt)) = true := by
  decide +kernel

theorem props13_1628 : (graphEndpointDecision (level13.getD 1628 dflt) && connCheck (level13.getD 1628 dflt) &&
    !graphPlanarDecision (level13.getD 1628 dflt)) = true := by
  decide +kernel

theorem props13_1629 : (graphEndpointDecision (level13.getD 1629 dflt) && connCheck (level13.getD 1629 dflt) &&
    !graphPlanarDecision (level13.getD 1629 dflt)) = true := by
  decide +kernel

theorem props13_chunk162 : ∀ i ∈ List.range' 1620 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 1620 ∨ i = 1621 ∨ i = 1622 ∨ i = 1623 ∨ i = 1624 ∨ i = 1625 ∨ i = 1626 ∨ i = 1627 ∨ i = 1628 ∨ i = 1629 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_1620, props13_1621, props13_1622, props13_1623, props13_1624, props13_1625, props13_1626, props13_1627, props13_1628, props13_1629]

end SymPlGH.Paper.Census
