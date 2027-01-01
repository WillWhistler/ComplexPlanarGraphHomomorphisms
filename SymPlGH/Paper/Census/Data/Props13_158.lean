module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_1580 : (graphEndpointDecision (level13.getD 1580 dflt) && connCheck (level13.getD 1580 dflt) &&
    !graphPlanarDecision (level13.getD 1580 dflt)) = true := by
  decide +kernel

theorem props13_1581 : (graphEndpointDecision (level13.getD 1581 dflt) && connCheck (level13.getD 1581 dflt) &&
    !graphPlanarDecision (level13.getD 1581 dflt)) = true := by
  decide +kernel

theorem props13_1582 : (graphEndpointDecision (level13.getD 1582 dflt) && connCheck (level13.getD 1582 dflt) &&
    !graphPlanarDecision (level13.getD 1582 dflt)) = true := by
  decide +kernel

theorem props13_1583 : (graphEndpointDecision (level13.getD 1583 dflt) && connCheck (level13.getD 1583 dflt) &&
    !graphPlanarDecision (level13.getD 1583 dflt)) = true := by
  decide +kernel

theorem props13_1584 : (graphEndpointDecision (level13.getD 1584 dflt) && connCheck (level13.getD 1584 dflt) &&
    !graphPlanarDecision (level13.getD 1584 dflt)) = true := by
  decide +kernel

theorem props13_1585 : (graphEndpointDecision (level13.getD 1585 dflt) && connCheck (level13.getD 1585 dflt) &&
    !graphPlanarDecision (level13.getD 1585 dflt)) = true := by
  decide +kernel

theorem props13_1586 : (graphEndpointDecision (level13.getD 1586 dflt) && connCheck (level13.getD 1586 dflt) &&
    !graphPlanarDecision (level13.getD 1586 dflt)) = true := by
  decide +kernel

theorem props13_1587 : (graphEndpointDecision (level13.getD 1587 dflt) && connCheck (level13.getD 1587 dflt) &&
    !graphPlanarDecision (level13.getD 1587 dflt)) = true := by
  decide +kernel

theorem props13_1588 : (graphEndpointDecision (level13.getD 1588 dflt) && connCheck (level13.getD 1588 dflt) &&
    !graphPlanarDecision (level13.getD 1588 dflt)) = true := by
  decide +kernel

theorem props13_1589 : (graphEndpointDecision (level13.getD 1589 dflt) && connCheck (level13.getD 1589 dflt) &&
    !graphPlanarDecision (level13.getD 1589 dflt)) = true := by
  decide +kernel

theorem props13_chunk158 : ∀ i ∈ List.range' 1580 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 1580 ∨ i = 1581 ∨ i = 1582 ∨ i = 1583 ∨ i = 1584 ∨ i = 1585 ∨ i = 1586 ∨ i = 1587 ∨ i = 1588 ∨ i = 1589 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_1580, props13_1581, props13_1582, props13_1583, props13_1584, props13_1585, props13_1586, props13_1587, props13_1588, props13_1589]

end SymPlGH.Paper.Census
