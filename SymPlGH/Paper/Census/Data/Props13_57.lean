module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_570 : (graphEndpointDecision (level13.getD 570 dflt) && connCheck (level13.getD 570 dflt) &&
    !graphPlanarDecision (level13.getD 570 dflt)) = true := by
  decide +kernel

theorem props13_571 : (graphEndpointDecision (level13.getD 571 dflt) && connCheck (level13.getD 571 dflt) &&
    !graphPlanarDecision (level13.getD 571 dflt)) = true := by
  decide +kernel

theorem props13_572 : (graphEndpointDecision (level13.getD 572 dflt) && connCheck (level13.getD 572 dflt) &&
    !graphPlanarDecision (level13.getD 572 dflt)) = true := by
  decide +kernel

theorem props13_573 : (graphEndpointDecision (level13.getD 573 dflt) && connCheck (level13.getD 573 dflt) &&
    !graphPlanarDecision (level13.getD 573 dflt)) = true := by
  decide +kernel

theorem props13_574 : (graphEndpointDecision (level13.getD 574 dflt) && connCheck (level13.getD 574 dflt) &&
    !graphPlanarDecision (level13.getD 574 dflt)) = true := by
  decide +kernel

theorem props13_575 : (graphEndpointDecision (level13.getD 575 dflt) && connCheck (level13.getD 575 dflt) &&
    !graphPlanarDecision (level13.getD 575 dflt)) = true := by
  decide +kernel

theorem props13_576 : (graphEndpointDecision (level13.getD 576 dflt) && connCheck (level13.getD 576 dflt) &&
    !graphPlanarDecision (level13.getD 576 dflt)) = true := by
  decide +kernel

theorem props13_577 : (graphEndpointDecision (level13.getD 577 dflt) && connCheck (level13.getD 577 dflt) &&
    !graphPlanarDecision (level13.getD 577 dflt)) = true := by
  decide +kernel

theorem props13_578 : (graphEndpointDecision (level13.getD 578 dflt) && connCheck (level13.getD 578 dflt) &&
    !graphPlanarDecision (level13.getD 578 dflt)) = true := by
  decide +kernel

theorem props13_579 : (graphEndpointDecision (level13.getD 579 dflt) && connCheck (level13.getD 579 dflt) &&
    !graphPlanarDecision (level13.getD 579 dflt)) = true := by
  decide +kernel

theorem props13_chunk57 : ∀ i ∈ List.range' 570 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 570 ∨ i = 571 ∨ i = 572 ∨ i = 573 ∨ i = 574 ∨ i = 575 ∨ i = 576 ∨ i = 577 ∨ i = 578 ∨ i = 579 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_570, props13_571, props13_572, props13_573, props13_574, props13_575, props13_576, props13_577, props13_578, props13_579]

end SymPlGH.Paper.Census
