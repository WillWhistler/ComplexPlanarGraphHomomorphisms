module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_1770 : (graphEndpointDecision (level13.getD 1770 dflt) && connCheck (level13.getD 1770 dflt) &&
    !graphPlanarDecision (level13.getD 1770 dflt)) = true := by
  decide +kernel

theorem props13_1771 : (graphEndpointDecision (level13.getD 1771 dflt) && connCheck (level13.getD 1771 dflt) &&
    !graphPlanarDecision (level13.getD 1771 dflt)) = true := by
  decide +kernel

theorem props13_1772 : (graphEndpointDecision (level13.getD 1772 dflt) && connCheck (level13.getD 1772 dflt) &&
    !graphPlanarDecision (level13.getD 1772 dflt)) = true := by
  decide +kernel

theorem props13_1773 : (graphEndpointDecision (level13.getD 1773 dflt) && connCheck (level13.getD 1773 dflt) &&
    !graphPlanarDecision (level13.getD 1773 dflt)) = true := by
  decide +kernel

theorem props13_1774 : (graphEndpointDecision (level13.getD 1774 dflt) && connCheck (level13.getD 1774 dflt) &&
    !graphPlanarDecision (level13.getD 1774 dflt)) = true := by
  decide +kernel

theorem props13_1775 : (graphEndpointDecision (level13.getD 1775 dflt) && connCheck (level13.getD 1775 dflt) &&
    !graphPlanarDecision (level13.getD 1775 dflt)) = true := by
  decide +kernel

theorem props13_1776 : (graphEndpointDecision (level13.getD 1776 dflt) && connCheck (level13.getD 1776 dflt) &&
    !graphPlanarDecision (level13.getD 1776 dflt)) = true := by
  decide +kernel

theorem props13_1777 : (graphEndpointDecision (level13.getD 1777 dflt) && connCheck (level13.getD 1777 dflt) &&
    !graphPlanarDecision (level13.getD 1777 dflt)) = true := by
  decide +kernel

theorem props13_1778 : (graphEndpointDecision (level13.getD 1778 dflt) && connCheck (level13.getD 1778 dflt) &&
    !graphPlanarDecision (level13.getD 1778 dflt)) = true := by
  decide +kernel

theorem props13_1779 : (graphEndpointDecision (level13.getD 1779 dflt) && connCheck (level13.getD 1779 dflt) &&
    !graphPlanarDecision (level13.getD 1779 dflt)) = true := by
  decide +kernel

theorem props13_chunk177 : ∀ i ∈ List.range' 1770 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 1770 ∨ i = 1771 ∨ i = 1772 ∨ i = 1773 ∨ i = 1774 ∨ i = 1775 ∨ i = 1776 ∨ i = 1777 ∨ i = 1778 ∨ i = 1779 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_1770, props13_1771, props13_1772, props13_1773, props13_1774, props13_1775, props13_1776, props13_1777, props13_1778, props13_1779]

end SymPlGH.Paper.Census
