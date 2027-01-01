module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_1760 : (graphEndpointDecision (level13.getD 1760 dflt) && connCheck (level13.getD 1760 dflt) &&
    !graphPlanarDecision (level13.getD 1760 dflt)) = true := by
  decide +kernel

theorem props13_1761 : (graphEndpointDecision (level13.getD 1761 dflt) && connCheck (level13.getD 1761 dflt) &&
    !graphPlanarDecision (level13.getD 1761 dflt)) = true := by
  decide +kernel

theorem props13_1762 : (graphEndpointDecision (level13.getD 1762 dflt) && connCheck (level13.getD 1762 dflt) &&
    !graphPlanarDecision (level13.getD 1762 dflt)) = true := by
  decide +kernel

theorem props13_1763 : (graphEndpointDecision (level13.getD 1763 dflt) && connCheck (level13.getD 1763 dflt) &&
    !graphPlanarDecision (level13.getD 1763 dflt)) = true := by
  decide +kernel

theorem props13_1764 : (graphEndpointDecision (level13.getD 1764 dflt) && connCheck (level13.getD 1764 dflt) &&
    !graphPlanarDecision (level13.getD 1764 dflt)) = true := by
  decide +kernel

theorem props13_1765 : (graphEndpointDecision (level13.getD 1765 dflt) && connCheck (level13.getD 1765 dflt) &&
    !graphPlanarDecision (level13.getD 1765 dflt)) = true := by
  decide +kernel

theorem props13_1766 : (graphEndpointDecision (level13.getD 1766 dflt) && connCheck (level13.getD 1766 dflt) &&
    !graphPlanarDecision (level13.getD 1766 dflt)) = true := by
  decide +kernel

theorem props13_1767 : (graphEndpointDecision (level13.getD 1767 dflt) && connCheck (level13.getD 1767 dflt) &&
    !graphPlanarDecision (level13.getD 1767 dflt)) = true := by
  decide +kernel

theorem props13_1768 : (graphEndpointDecision (level13.getD 1768 dflt) && connCheck (level13.getD 1768 dflt) &&
    !graphPlanarDecision (level13.getD 1768 dflt)) = true := by
  decide +kernel

theorem props13_1769 : (graphEndpointDecision (level13.getD 1769 dflt) && connCheck (level13.getD 1769 dflt) &&
    !graphPlanarDecision (level13.getD 1769 dflt)) = true := by
  decide +kernel

theorem props13_chunk176 : ∀ i ∈ List.range' 1760 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 1760 ∨ i = 1761 ∨ i = 1762 ∨ i = 1763 ∨ i = 1764 ∨ i = 1765 ∨ i = 1766 ∨ i = 1767 ∨ i = 1768 ∨ i = 1769 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_1760, props13_1761, props13_1762, props13_1763, props13_1764, props13_1765, props13_1766, props13_1767, props13_1768, props13_1769]

end SymPlGH.Paper.Census
