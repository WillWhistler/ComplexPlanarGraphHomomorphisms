module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_1710 : (graphEndpointDecision (level13.getD 1710 dflt) && connCheck (level13.getD 1710 dflt) &&
    !graphPlanarDecision (level13.getD 1710 dflt)) = true := by
  decide +kernel

theorem props13_1711 : (graphEndpointDecision (level13.getD 1711 dflt) && connCheck (level13.getD 1711 dflt) &&
    !graphPlanarDecision (level13.getD 1711 dflt)) = true := by
  decide +kernel

theorem props13_1712 : (graphEndpointDecision (level13.getD 1712 dflt) && connCheck (level13.getD 1712 dflt) &&
    !graphPlanarDecision (level13.getD 1712 dflt)) = true := by
  decide +kernel

theorem props13_1713 : (graphEndpointDecision (level13.getD 1713 dflt) && connCheck (level13.getD 1713 dflt) &&
    !graphPlanarDecision (level13.getD 1713 dflt)) = true := by
  decide +kernel

theorem props13_1714 : (graphEndpointDecision (level13.getD 1714 dflt) && connCheck (level13.getD 1714 dflt) &&
    !graphPlanarDecision (level13.getD 1714 dflt)) = true := by
  decide +kernel

theorem props13_1715 : (graphEndpointDecision (level13.getD 1715 dflt) && connCheck (level13.getD 1715 dflt) &&
    !graphPlanarDecision (level13.getD 1715 dflt)) = true := by
  decide +kernel

theorem props13_1716 : (graphEndpointDecision (level13.getD 1716 dflt) && connCheck (level13.getD 1716 dflt) &&
    !graphPlanarDecision (level13.getD 1716 dflt)) = true := by
  decide +kernel

theorem props13_1717 : (graphEndpointDecision (level13.getD 1717 dflt) && connCheck (level13.getD 1717 dflt) &&
    !graphPlanarDecision (level13.getD 1717 dflt)) = true := by
  decide +kernel

theorem props13_1718 : (graphEndpointDecision (level13.getD 1718 dflt) && connCheck (level13.getD 1718 dflt) &&
    !graphPlanarDecision (level13.getD 1718 dflt)) = true := by
  decide +kernel

theorem props13_1719 : (graphEndpointDecision (level13.getD 1719 dflt) && connCheck (level13.getD 1719 dflt) &&
    !graphPlanarDecision (level13.getD 1719 dflt)) = true := by
  decide +kernel

theorem props13_chunk171 : ∀ i ∈ List.range' 1710 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 1710 ∨ i = 1711 ∨ i = 1712 ∨ i = 1713 ∨ i = 1714 ∨ i = 1715 ∨ i = 1716 ∨ i = 1717 ∨ i = 1718 ∨ i = 1719 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_1710, props13_1711, props13_1712, props13_1713, props13_1714, props13_1715, props13_1716, props13_1717, props13_1718, props13_1719]

end SymPlGH.Paper.Census
