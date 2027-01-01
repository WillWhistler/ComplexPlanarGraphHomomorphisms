module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_1610 : (graphEndpointDecision (level13.getD 1610 dflt) && connCheck (level13.getD 1610 dflt) &&
    !graphPlanarDecision (level13.getD 1610 dflt)) = true := by
  decide +kernel

theorem props13_1611 : (graphEndpointDecision (level13.getD 1611 dflt) && connCheck (level13.getD 1611 dflt) &&
    !graphPlanarDecision (level13.getD 1611 dflt)) = true := by
  decide +kernel

theorem props13_1612 : (graphEndpointDecision (level13.getD 1612 dflt) && connCheck (level13.getD 1612 dflt) &&
    !graphPlanarDecision (level13.getD 1612 dflt)) = true := by
  decide +kernel

theorem props13_1613 : (graphEndpointDecision (level13.getD 1613 dflt) && connCheck (level13.getD 1613 dflt) &&
    !graphPlanarDecision (level13.getD 1613 dflt)) = true := by
  decide +kernel

theorem props13_1614 : (graphEndpointDecision (level13.getD 1614 dflt) && connCheck (level13.getD 1614 dflt) &&
    !graphPlanarDecision (level13.getD 1614 dflt)) = true := by
  decide +kernel

theorem props13_1615 : (graphEndpointDecision (level13.getD 1615 dflt) && connCheck (level13.getD 1615 dflt) &&
    !graphPlanarDecision (level13.getD 1615 dflt)) = true := by
  decide +kernel

theorem props13_1616 : (graphEndpointDecision (level13.getD 1616 dflt) && connCheck (level13.getD 1616 dflt) &&
    !graphPlanarDecision (level13.getD 1616 dflt)) = true := by
  decide +kernel

theorem props13_1617 : (graphEndpointDecision (level13.getD 1617 dflt) && connCheck (level13.getD 1617 dflt) &&
    !graphPlanarDecision (level13.getD 1617 dflt)) = true := by
  decide +kernel

theorem props13_1618 : (graphEndpointDecision (level13.getD 1618 dflt) && connCheck (level13.getD 1618 dflt) &&
    !graphPlanarDecision (level13.getD 1618 dflt)) = true := by
  decide +kernel

theorem props13_1619 : (graphEndpointDecision (level13.getD 1619 dflt) && connCheck (level13.getD 1619 dflt) &&
    !graphPlanarDecision (level13.getD 1619 dflt)) = true := by
  decide +kernel

theorem props13_chunk161 : ∀ i ∈ List.range' 1610 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 1610 ∨ i = 1611 ∨ i = 1612 ∨ i = 1613 ∨ i = 1614 ∨ i = 1615 ∨ i = 1616 ∨ i = 1617 ∨ i = 1618 ∨ i = 1619 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_1610, props13_1611, props13_1612, props13_1613, props13_1614, props13_1615, props13_1616, props13_1617, props13_1618, props13_1619]

end SymPlGH.Paper.Census
