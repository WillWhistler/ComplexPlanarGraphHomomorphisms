module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_1730 : (graphEndpointDecision (level13.getD 1730 dflt) && connCheck (level13.getD 1730 dflt) &&
    !graphPlanarDecision (level13.getD 1730 dflt)) = true := by
  decide +kernel

theorem props13_1731 : (graphEndpointDecision (level13.getD 1731 dflt) && connCheck (level13.getD 1731 dflt) &&
    !graphPlanarDecision (level13.getD 1731 dflt)) = true := by
  decide +kernel

theorem props13_1732 : (graphEndpointDecision (level13.getD 1732 dflt) && connCheck (level13.getD 1732 dflt) &&
    !graphPlanarDecision (level13.getD 1732 dflt)) = true := by
  decide +kernel

theorem props13_1733 : (graphEndpointDecision (level13.getD 1733 dflt) && connCheck (level13.getD 1733 dflt) &&
    !graphPlanarDecision (level13.getD 1733 dflt)) = true := by
  decide +kernel

theorem props13_1734 : (graphEndpointDecision (level13.getD 1734 dflt) && connCheck (level13.getD 1734 dflt) &&
    !graphPlanarDecision (level13.getD 1734 dflt)) = true := by
  decide +kernel

theorem props13_1735 : (graphEndpointDecision (level13.getD 1735 dflt) && connCheck (level13.getD 1735 dflt) &&
    !graphPlanarDecision (level13.getD 1735 dflt)) = true := by
  decide +kernel

theorem props13_1736 : (graphEndpointDecision (level13.getD 1736 dflt) && connCheck (level13.getD 1736 dflt) &&
    !graphPlanarDecision (level13.getD 1736 dflt)) = true := by
  decide +kernel

theorem props13_1737 : (graphEndpointDecision (level13.getD 1737 dflt) && connCheck (level13.getD 1737 dflt) &&
    !graphPlanarDecision (level13.getD 1737 dflt)) = true := by
  decide +kernel

theorem props13_1738 : (graphEndpointDecision (level13.getD 1738 dflt) && connCheck (level13.getD 1738 dflt) &&
    !graphPlanarDecision (level13.getD 1738 dflt)) = true := by
  decide +kernel

theorem props13_1739 : (graphEndpointDecision (level13.getD 1739 dflt) && connCheck (level13.getD 1739 dflt) &&
    !graphPlanarDecision (level13.getD 1739 dflt)) = true := by
  decide +kernel

theorem props13_chunk173 : ∀ i ∈ List.range' 1730 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 1730 ∨ i = 1731 ∨ i = 1732 ∨ i = 1733 ∨ i = 1734 ∨ i = 1735 ∨ i = 1736 ∨ i = 1737 ∨ i = 1738 ∨ i = 1739 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_1730, props13_1731, props13_1732, props13_1733, props13_1734, props13_1735, props13_1736, props13_1737, props13_1738, props13_1739]

end SymPlGH.Paper.Census
