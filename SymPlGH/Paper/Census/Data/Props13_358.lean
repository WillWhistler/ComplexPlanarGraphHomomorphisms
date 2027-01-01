module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_3580 : (graphEndpointDecision (level13.getD 3580 dflt) && connCheck (level13.getD 3580 dflt) &&
    !graphPlanarDecision (level13.getD 3580 dflt)) = true := by
  decide +kernel

theorem props13_3581 : (graphEndpointDecision (level13.getD 3581 dflt) && connCheck (level13.getD 3581 dflt) &&
    !graphPlanarDecision (level13.getD 3581 dflt)) = true := by
  decide +kernel

theorem props13_3582 : (graphEndpointDecision (level13.getD 3582 dflt) && connCheck (level13.getD 3582 dflt) &&
    !graphPlanarDecision (level13.getD 3582 dflt)) = true := by
  decide +kernel

theorem props13_3583 : (graphEndpointDecision (level13.getD 3583 dflt) && connCheck (level13.getD 3583 dflt) &&
    !graphPlanarDecision (level13.getD 3583 dflt)) = true := by
  decide +kernel

theorem props13_3584 : (graphEndpointDecision (level13.getD 3584 dflt) && connCheck (level13.getD 3584 dflt) &&
    !graphPlanarDecision (level13.getD 3584 dflt)) = true := by
  decide +kernel

theorem props13_3585 : (graphEndpointDecision (level13.getD 3585 dflt) && connCheck (level13.getD 3585 dflt) &&
    !graphPlanarDecision (level13.getD 3585 dflt)) = true := by
  decide +kernel

theorem props13_3586 : (graphEndpointDecision (level13.getD 3586 dflt) && connCheck (level13.getD 3586 dflt) &&
    !graphPlanarDecision (level13.getD 3586 dflt)) = true := by
  decide +kernel

theorem props13_3587 : (graphEndpointDecision (level13.getD 3587 dflt) && connCheck (level13.getD 3587 dflt) &&
    !graphPlanarDecision (level13.getD 3587 dflt)) = true := by
  decide +kernel

theorem props13_3588 : (graphEndpointDecision (level13.getD 3588 dflt) && connCheck (level13.getD 3588 dflt) &&
    !graphPlanarDecision (level13.getD 3588 dflt)) = true := by
  decide +kernel

theorem props13_3589 : (graphEndpointDecision (level13.getD 3589 dflt) && connCheck (level13.getD 3589 dflt) &&
    !graphPlanarDecision (level13.getD 3589 dflt)) = true := by
  decide +kernel

theorem props13_chunk358 : ∀ i ∈ List.range' 3580 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 3580 ∨ i = 3581 ∨ i = 3582 ∨ i = 3583 ∨ i = 3584 ∨ i = 3585 ∨ i = 3586 ∨ i = 3587 ∨ i = 3588 ∨ i = 3589 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_3580, props13_3581, props13_3582, props13_3583, props13_3584, props13_3585, props13_3586, props13_3587, props13_3588, props13_3589]

end SymPlGH.Paper.Census
