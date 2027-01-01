module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_1740 : (graphEndpointDecision (level13.getD 1740 dflt) && connCheck (level13.getD 1740 dflt) &&
    !graphPlanarDecision (level13.getD 1740 dflt)) = true := by
  decide +kernel

theorem props13_1741 : (graphEndpointDecision (level13.getD 1741 dflt) && connCheck (level13.getD 1741 dflt) &&
    !graphPlanarDecision (level13.getD 1741 dflt)) = true := by
  decide +kernel

theorem props13_1742 : (graphEndpointDecision (level13.getD 1742 dflt) && connCheck (level13.getD 1742 dflt) &&
    !graphPlanarDecision (level13.getD 1742 dflt)) = true := by
  decide +kernel

theorem props13_1743 : (graphEndpointDecision (level13.getD 1743 dflt) && connCheck (level13.getD 1743 dflt) &&
    !graphPlanarDecision (level13.getD 1743 dflt)) = true := by
  decide +kernel

theorem props13_1744 : (graphEndpointDecision (level13.getD 1744 dflt) && connCheck (level13.getD 1744 dflt) &&
    !graphPlanarDecision (level13.getD 1744 dflt)) = true := by
  decide +kernel

theorem props13_1745 : (graphEndpointDecision (level13.getD 1745 dflt) && connCheck (level13.getD 1745 dflt) &&
    !graphPlanarDecision (level13.getD 1745 dflt)) = true := by
  decide +kernel

theorem props13_1746 : (graphEndpointDecision (level13.getD 1746 dflt) && connCheck (level13.getD 1746 dflt) &&
    !graphPlanarDecision (level13.getD 1746 dflt)) = true := by
  decide +kernel

theorem props13_1747 : (graphEndpointDecision (level13.getD 1747 dflt) && connCheck (level13.getD 1747 dflt) &&
    !graphPlanarDecision (level13.getD 1747 dflt)) = true := by
  decide +kernel

theorem props13_1748 : (graphEndpointDecision (level13.getD 1748 dflt) && connCheck (level13.getD 1748 dflt) &&
    !graphPlanarDecision (level13.getD 1748 dflt)) = true := by
  decide +kernel

theorem props13_1749 : (graphEndpointDecision (level13.getD 1749 dflt) && connCheck (level13.getD 1749 dflt) &&
    !graphPlanarDecision (level13.getD 1749 dflt)) = true := by
  decide +kernel

theorem props13_chunk174 : ∀ i ∈ List.range' 1740 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 1740 ∨ i = 1741 ∨ i = 1742 ∨ i = 1743 ∨ i = 1744 ∨ i = 1745 ∨ i = 1746 ∨ i = 1747 ∨ i = 1748 ∨ i = 1749 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_1740, props13_1741, props13_1742, props13_1743, props13_1744, props13_1745, props13_1746, props13_1747, props13_1748, props13_1749]

end SymPlGH.Paper.Census
