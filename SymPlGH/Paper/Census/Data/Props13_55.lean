module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_550 : (graphEndpointDecision (level13.getD 550 dflt) && connCheck (level13.getD 550 dflt) &&
    !graphPlanarDecision (level13.getD 550 dflt)) = true := by
  decide +kernel

theorem props13_551 : (graphEndpointDecision (level13.getD 551 dflt) && connCheck (level13.getD 551 dflt) &&
    !graphPlanarDecision (level13.getD 551 dflt)) = true := by
  decide +kernel

theorem props13_552 : (graphEndpointDecision (level13.getD 552 dflt) && connCheck (level13.getD 552 dflt) &&
    !graphPlanarDecision (level13.getD 552 dflt)) = true := by
  decide +kernel

theorem props13_553 : (graphEndpointDecision (level13.getD 553 dflt) && connCheck (level13.getD 553 dflt) &&
    !graphPlanarDecision (level13.getD 553 dflt)) = true := by
  decide +kernel

theorem props13_554 : (graphEndpointDecision (level13.getD 554 dflt) && connCheck (level13.getD 554 dflt) &&
    !graphPlanarDecision (level13.getD 554 dflt)) = true := by
  decide +kernel

theorem props13_555 : (graphEndpointDecision (level13.getD 555 dflt) && connCheck (level13.getD 555 dflt) &&
    !graphPlanarDecision (level13.getD 555 dflt)) = true := by
  decide +kernel

theorem props13_556 : (graphEndpointDecision (level13.getD 556 dflt) && connCheck (level13.getD 556 dflt) &&
    !graphPlanarDecision (level13.getD 556 dflt)) = true := by
  decide +kernel

theorem props13_557 : (graphEndpointDecision (level13.getD 557 dflt) && connCheck (level13.getD 557 dflt) &&
    !graphPlanarDecision (level13.getD 557 dflt)) = true := by
  decide +kernel

theorem props13_558 : (graphEndpointDecision (level13.getD 558 dflt) && connCheck (level13.getD 558 dflt) &&
    !graphPlanarDecision (level13.getD 558 dflt)) = true := by
  decide +kernel

theorem props13_559 : (graphEndpointDecision (level13.getD 559 dflt) && connCheck (level13.getD 559 dflt) &&
    !graphPlanarDecision (level13.getD 559 dflt)) = true := by
  decide +kernel

theorem props13_chunk55 : ∀ i ∈ List.range' 550 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 550 ∨ i = 551 ∨ i = 552 ∨ i = 553 ∨ i = 554 ∨ i = 555 ∨ i = 556 ∨ i = 557 ∨ i = 558 ∨ i = 559 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_550, props13_551, props13_552, props13_553, props13_554, props13_555, props13_556, props13_557, props13_558, props13_559]

end SymPlGH.Paper.Census
