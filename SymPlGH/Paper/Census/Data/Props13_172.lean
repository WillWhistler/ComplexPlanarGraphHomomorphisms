module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_1720 : (graphEndpointDecision (level13.getD 1720 dflt) && connCheck (level13.getD 1720 dflt) &&
    !graphPlanarDecision (level13.getD 1720 dflt)) = true := by
  decide +kernel

theorem props13_1721 : (graphEndpointDecision (level13.getD 1721 dflt) && connCheck (level13.getD 1721 dflt) &&
    !graphPlanarDecision (level13.getD 1721 dflt)) = true := by
  decide +kernel

theorem props13_1722 : (graphEndpointDecision (level13.getD 1722 dflt) && connCheck (level13.getD 1722 dflt) &&
    !graphPlanarDecision (level13.getD 1722 dflt)) = true := by
  decide +kernel

theorem props13_1723 : (graphEndpointDecision (level13.getD 1723 dflt) && connCheck (level13.getD 1723 dflt) &&
    !graphPlanarDecision (level13.getD 1723 dflt)) = true := by
  decide +kernel

theorem props13_1724 : (graphEndpointDecision (level13.getD 1724 dflt) && connCheck (level13.getD 1724 dflt) &&
    !graphPlanarDecision (level13.getD 1724 dflt)) = true := by
  decide +kernel

theorem props13_1725 : (graphEndpointDecision (level13.getD 1725 dflt) && connCheck (level13.getD 1725 dflt) &&
    !graphPlanarDecision (level13.getD 1725 dflt)) = true := by
  decide +kernel

theorem props13_1726 : (graphEndpointDecision (level13.getD 1726 dflt) && connCheck (level13.getD 1726 dflt) &&
    !graphPlanarDecision (level13.getD 1726 dflt)) = true := by
  decide +kernel

theorem props13_1727 : (graphEndpointDecision (level13.getD 1727 dflt) && connCheck (level13.getD 1727 dflt) &&
    !graphPlanarDecision (level13.getD 1727 dflt)) = true := by
  decide +kernel

theorem props13_1728 : (graphEndpointDecision (level13.getD 1728 dflt) && connCheck (level13.getD 1728 dflt) &&
    !graphPlanarDecision (level13.getD 1728 dflt)) = true := by
  decide +kernel

theorem props13_1729 : (graphEndpointDecision (level13.getD 1729 dflt) && connCheck (level13.getD 1729 dflt) &&
    !graphPlanarDecision (level13.getD 1729 dflt)) = true := by
  decide +kernel

theorem props13_chunk172 : ∀ i ∈ List.range' 1720 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 1720 ∨ i = 1721 ∨ i = 1722 ∨ i = 1723 ∨ i = 1724 ∨ i = 1725 ∨ i = 1726 ∨ i = 1727 ∨ i = 1728 ∨ i = 1729 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_1720, props13_1721, props13_1722, props13_1723, props13_1724, props13_1725, props13_1726, props13_1727, props13_1728, props13_1729]

end SymPlGH.Paper.Census
