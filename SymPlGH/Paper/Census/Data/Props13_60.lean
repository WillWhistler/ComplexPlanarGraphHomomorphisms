module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_600 : (graphEndpointDecision (level13.getD 600 dflt) && connCheck (level13.getD 600 dflt) &&
    !graphPlanarDecision (level13.getD 600 dflt)) = true := by
  decide +kernel

theorem props13_601 : (graphEndpointDecision (level13.getD 601 dflt) && connCheck (level13.getD 601 dflt) &&
    !graphPlanarDecision (level13.getD 601 dflt)) = true := by
  decide +kernel

theorem props13_602 : (graphEndpointDecision (level13.getD 602 dflt) && connCheck (level13.getD 602 dflt) &&
    !graphPlanarDecision (level13.getD 602 dflt)) = true := by
  decide +kernel

theorem props13_603 : (graphEndpointDecision (level13.getD 603 dflt) && connCheck (level13.getD 603 dflt) &&
    !graphPlanarDecision (level13.getD 603 dflt)) = true := by
  decide +kernel

theorem props13_604 : (graphEndpointDecision (level13.getD 604 dflt) && connCheck (level13.getD 604 dflt) &&
    !graphPlanarDecision (level13.getD 604 dflt)) = true := by
  decide +kernel

theorem props13_605 : (graphEndpointDecision (level13.getD 605 dflt) && connCheck (level13.getD 605 dflt) &&
    !graphPlanarDecision (level13.getD 605 dflt)) = true := by
  decide +kernel

theorem props13_606 : (graphEndpointDecision (level13.getD 606 dflt) && connCheck (level13.getD 606 dflt) &&
    !graphPlanarDecision (level13.getD 606 dflt)) = true := by
  decide +kernel

theorem props13_607 : (graphEndpointDecision (level13.getD 607 dflt) && connCheck (level13.getD 607 dflt) &&
    !graphPlanarDecision (level13.getD 607 dflt)) = true := by
  decide +kernel

theorem props13_608 : (graphEndpointDecision (level13.getD 608 dflt) && connCheck (level13.getD 608 dflt) &&
    !graphPlanarDecision (level13.getD 608 dflt)) = true := by
  decide +kernel

theorem props13_609 : (graphEndpointDecision (level13.getD 609 dflt) && connCheck (level13.getD 609 dflt) &&
    !graphPlanarDecision (level13.getD 609 dflt)) = true := by
  decide +kernel

theorem props13_chunk60 : ∀ i ∈ List.range' 600 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 600 ∨ i = 601 ∨ i = 602 ∨ i = 603 ∨ i = 604 ∨ i = 605 ∨ i = 606 ∨ i = 607 ∨ i = 608 ∨ i = 609 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_600, props13_601, props13_602, props13_603, props13_604, props13_605, props13_606, props13_607, props13_608, props13_609]

end SymPlGH.Paper.Census
