module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_530 : (graphEndpointDecision (level13.getD 530 dflt) && connCheck (level13.getD 530 dflt) &&
    !graphPlanarDecision (level13.getD 530 dflt)) = true := by
  decide +kernel

theorem props13_531 : (graphEndpointDecision (level13.getD 531 dflt) && connCheck (level13.getD 531 dflt) &&
    !graphPlanarDecision (level13.getD 531 dflt)) = true := by
  decide +kernel

theorem props13_532 : (graphEndpointDecision (level13.getD 532 dflt) && connCheck (level13.getD 532 dflt) &&
    !graphPlanarDecision (level13.getD 532 dflt)) = true := by
  decide +kernel

theorem props13_533 : (graphEndpointDecision (level13.getD 533 dflt) && connCheck (level13.getD 533 dflt) &&
    !graphPlanarDecision (level13.getD 533 dflt)) = true := by
  decide +kernel

theorem props13_534 : (graphEndpointDecision (level13.getD 534 dflt) && connCheck (level13.getD 534 dflt) &&
    !graphPlanarDecision (level13.getD 534 dflt)) = true := by
  decide +kernel

theorem props13_535 : (graphEndpointDecision (level13.getD 535 dflt) && connCheck (level13.getD 535 dflt) &&
    !graphPlanarDecision (level13.getD 535 dflt)) = true := by
  decide +kernel

theorem props13_536 : (graphEndpointDecision (level13.getD 536 dflt) && connCheck (level13.getD 536 dflt) &&
    !graphPlanarDecision (level13.getD 536 dflt)) = true := by
  decide +kernel

theorem props13_537 : (graphEndpointDecision (level13.getD 537 dflt) && connCheck (level13.getD 537 dflt) &&
    !graphPlanarDecision (level13.getD 537 dflt)) = true := by
  decide +kernel

theorem props13_538 : (graphEndpointDecision (level13.getD 538 dflt) && connCheck (level13.getD 538 dflt) &&
    !graphPlanarDecision (level13.getD 538 dflt)) = true := by
  decide +kernel

theorem props13_539 : (graphEndpointDecision (level13.getD 539 dflt) && connCheck (level13.getD 539 dflt) &&
    !graphPlanarDecision (level13.getD 539 dflt)) = true := by
  decide +kernel

theorem props13_chunk53 : ∀ i ∈ List.range' 530 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 530 ∨ i = 531 ∨ i = 532 ∨ i = 533 ∨ i = 534 ∨ i = 535 ∨ i = 536 ∨ i = 537 ∨ i = 538 ∨ i = 539 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_530, props13_531, props13_532, props13_533, props13_534, props13_535, props13_536, props13_537, props13_538, props13_539]

end SymPlGH.Paper.Census
