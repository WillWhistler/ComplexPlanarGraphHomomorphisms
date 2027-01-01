module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_1690 : (graphEndpointDecision (level13.getD 1690 dflt) && connCheck (level13.getD 1690 dflt) &&
    !graphPlanarDecision (level13.getD 1690 dflt)) = true := by
  decide +kernel

theorem props13_1691 : (graphEndpointDecision (level13.getD 1691 dflt) && connCheck (level13.getD 1691 dflt) &&
    !graphPlanarDecision (level13.getD 1691 dflt)) = true := by
  decide +kernel

theorem props13_1692 : (graphEndpointDecision (level13.getD 1692 dflt) && connCheck (level13.getD 1692 dflt) &&
    !graphPlanarDecision (level13.getD 1692 dflt)) = true := by
  decide +kernel

theorem props13_1693 : (graphEndpointDecision (level13.getD 1693 dflt) && connCheck (level13.getD 1693 dflt) &&
    !graphPlanarDecision (level13.getD 1693 dflt)) = true := by
  decide +kernel

theorem props13_1694 : (graphEndpointDecision (level13.getD 1694 dflt) && connCheck (level13.getD 1694 dflt) &&
    !graphPlanarDecision (level13.getD 1694 dflt)) = true := by
  decide +kernel

theorem props13_1695 : (graphEndpointDecision (level13.getD 1695 dflt) && connCheck (level13.getD 1695 dflt) &&
    !graphPlanarDecision (level13.getD 1695 dflt)) = true := by
  decide +kernel

theorem props13_1696 : (graphEndpointDecision (level13.getD 1696 dflt) && connCheck (level13.getD 1696 dflt) &&
    !graphPlanarDecision (level13.getD 1696 dflt)) = true := by
  decide +kernel

theorem props13_1697 : (graphEndpointDecision (level13.getD 1697 dflt) && connCheck (level13.getD 1697 dflt) &&
    !graphPlanarDecision (level13.getD 1697 dflt)) = true := by
  decide +kernel

theorem props13_1698 : (graphEndpointDecision (level13.getD 1698 dflt) && connCheck (level13.getD 1698 dflt) &&
    !graphPlanarDecision (level13.getD 1698 dflt)) = true := by
  decide +kernel

theorem props13_1699 : (graphEndpointDecision (level13.getD 1699 dflt) && connCheck (level13.getD 1699 dflt) &&
    !graphPlanarDecision (level13.getD 1699 dflt)) = true := by
  decide +kernel

theorem props13_chunk169 : ∀ i ∈ List.range' 1690 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 1690 ∨ i = 1691 ∨ i = 1692 ∨ i = 1693 ∨ i = 1694 ∨ i = 1695 ∨ i = 1696 ∨ i = 1697 ∨ i = 1698 ∨ i = 1699 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_1690, props13_1691, props13_1692, props13_1693, props13_1694, props13_1695, props13_1696, props13_1697, props13_1698, props13_1699]

end SymPlGH.Paper.Census
