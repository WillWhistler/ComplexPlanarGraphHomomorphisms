module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_1670 : (graphEndpointDecision (level13.getD 1670 dflt) && connCheck (level13.getD 1670 dflt) &&
    !graphPlanarDecision (level13.getD 1670 dflt)) = true := by
  decide +kernel

theorem props13_1671 : (graphEndpointDecision (level13.getD 1671 dflt) && connCheck (level13.getD 1671 dflt) &&
    !graphPlanarDecision (level13.getD 1671 dflt)) = true := by
  decide +kernel

theorem props13_1672 : (graphEndpointDecision (level13.getD 1672 dflt) && connCheck (level13.getD 1672 dflt) &&
    !graphPlanarDecision (level13.getD 1672 dflt)) = true := by
  decide +kernel

theorem props13_1673 : (graphEndpointDecision (level13.getD 1673 dflt) && connCheck (level13.getD 1673 dflt) &&
    !graphPlanarDecision (level13.getD 1673 dflt)) = true := by
  decide +kernel

theorem props13_1674 : (graphEndpointDecision (level13.getD 1674 dflt) && connCheck (level13.getD 1674 dflt) &&
    !graphPlanarDecision (level13.getD 1674 dflt)) = true := by
  decide +kernel

theorem props13_1675 : (graphEndpointDecision (level13.getD 1675 dflt) && connCheck (level13.getD 1675 dflt) &&
    !graphPlanarDecision (level13.getD 1675 dflt)) = true := by
  decide +kernel

theorem props13_1676 : (graphEndpointDecision (level13.getD 1676 dflt) && connCheck (level13.getD 1676 dflt) &&
    !graphPlanarDecision (level13.getD 1676 dflt)) = true := by
  decide +kernel

theorem props13_1677 : (graphEndpointDecision (level13.getD 1677 dflt) && connCheck (level13.getD 1677 dflt) &&
    !graphPlanarDecision (level13.getD 1677 dflt)) = true := by
  decide +kernel

theorem props13_1678 : (graphEndpointDecision (level13.getD 1678 dflt) && connCheck (level13.getD 1678 dflt) &&
    !graphPlanarDecision (level13.getD 1678 dflt)) = true := by
  decide +kernel

theorem props13_1679 : (graphEndpointDecision (level13.getD 1679 dflt) && connCheck (level13.getD 1679 dflt) &&
    !graphPlanarDecision (level13.getD 1679 dflt)) = true := by
  decide +kernel

theorem props13_chunk167 : ∀ i ∈ List.range' 1670 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 1670 ∨ i = 1671 ∨ i = 1672 ∨ i = 1673 ∨ i = 1674 ∨ i = 1675 ∨ i = 1676 ∨ i = 1677 ∨ i = 1678 ∨ i = 1679 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_1670, props13_1671, props13_1672, props13_1673, props13_1674, props13_1675, props13_1676, props13_1677, props13_1678, props13_1679]

end SymPlGH.Paper.Census
