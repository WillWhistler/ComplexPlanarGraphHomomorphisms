module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_1750 : (graphEndpointDecision (level13.getD 1750 dflt) && connCheck (level13.getD 1750 dflt) &&
    !graphPlanarDecision (level13.getD 1750 dflt)) = true := by
  decide +kernel

theorem props13_1751 : (graphEndpointDecision (level13.getD 1751 dflt) && connCheck (level13.getD 1751 dflt) &&
    !graphPlanarDecision (level13.getD 1751 dflt)) = true := by
  decide +kernel

theorem props13_1752 : (graphEndpointDecision (level13.getD 1752 dflt) && connCheck (level13.getD 1752 dflt) &&
    !graphPlanarDecision (level13.getD 1752 dflt)) = true := by
  decide +kernel

theorem props13_1753 : (graphEndpointDecision (level13.getD 1753 dflt) && connCheck (level13.getD 1753 dflt) &&
    !graphPlanarDecision (level13.getD 1753 dflt)) = true := by
  decide +kernel

theorem props13_1754 : (graphEndpointDecision (level13.getD 1754 dflt) && connCheck (level13.getD 1754 dflt) &&
    !graphPlanarDecision (level13.getD 1754 dflt)) = true := by
  decide +kernel

theorem props13_1755 : (graphEndpointDecision (level13.getD 1755 dflt) && connCheck (level13.getD 1755 dflt) &&
    !graphPlanarDecision (level13.getD 1755 dflt)) = true := by
  decide +kernel

theorem props13_1756 : (graphEndpointDecision (level13.getD 1756 dflt) && connCheck (level13.getD 1756 dflt) &&
    !graphPlanarDecision (level13.getD 1756 dflt)) = true := by
  decide +kernel

theorem props13_1757 : (graphEndpointDecision (level13.getD 1757 dflt) && connCheck (level13.getD 1757 dflt) &&
    !graphPlanarDecision (level13.getD 1757 dflt)) = true := by
  decide +kernel

theorem props13_1758 : (graphEndpointDecision (level13.getD 1758 dflt) && connCheck (level13.getD 1758 dflt) &&
    !graphPlanarDecision (level13.getD 1758 dflt)) = true := by
  decide +kernel

theorem props13_1759 : (graphEndpointDecision (level13.getD 1759 dflt) && connCheck (level13.getD 1759 dflt) &&
    !graphPlanarDecision (level13.getD 1759 dflt)) = true := by
  decide +kernel

theorem props13_chunk175 : ∀ i ∈ List.range' 1750 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 1750 ∨ i = 1751 ∨ i = 1752 ∨ i = 1753 ∨ i = 1754 ∨ i = 1755 ∨ i = 1756 ∨ i = 1757 ∨ i = 1758 ∨ i = 1759 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_1750, props13_1751, props13_1752, props13_1753, props13_1754, props13_1755, props13_1756, props13_1757, props13_1758, props13_1759]

end SymPlGH.Paper.Census
