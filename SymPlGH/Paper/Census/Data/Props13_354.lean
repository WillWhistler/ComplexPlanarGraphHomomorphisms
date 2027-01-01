module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_3540 : (graphEndpointDecision (level13.getD 3540 dflt) && connCheck (level13.getD 3540 dflt) &&
    !graphPlanarDecision (level13.getD 3540 dflt)) = true := by
  decide +kernel

theorem props13_3541 : (graphEndpointDecision (level13.getD 3541 dflt) && connCheck (level13.getD 3541 dflt) &&
    !graphPlanarDecision (level13.getD 3541 dflt)) = true := by
  decide +kernel

theorem props13_3542 : (graphEndpointDecision (level13.getD 3542 dflt) && connCheck (level13.getD 3542 dflt) &&
    !graphPlanarDecision (level13.getD 3542 dflt)) = true := by
  decide +kernel

theorem props13_3543 : (graphEndpointDecision (level13.getD 3543 dflt) && connCheck (level13.getD 3543 dflt) &&
    !graphPlanarDecision (level13.getD 3543 dflt)) = true := by
  decide +kernel

theorem props13_3544 : (graphEndpointDecision (level13.getD 3544 dflt) && connCheck (level13.getD 3544 dflt) &&
    !graphPlanarDecision (level13.getD 3544 dflt)) = true := by
  decide +kernel

theorem props13_3545 : (graphEndpointDecision (level13.getD 3545 dflt) && connCheck (level13.getD 3545 dflt) &&
    !graphPlanarDecision (level13.getD 3545 dflt)) = true := by
  decide +kernel

theorem props13_3546 : (graphEndpointDecision (level13.getD 3546 dflt) && connCheck (level13.getD 3546 dflt) &&
    !graphPlanarDecision (level13.getD 3546 dflt)) = true := by
  decide +kernel

theorem props13_3547 : (graphEndpointDecision (level13.getD 3547 dflt) && connCheck (level13.getD 3547 dflt) &&
    !graphPlanarDecision (level13.getD 3547 dflt)) = true := by
  decide +kernel

theorem props13_3548 : (graphEndpointDecision (level13.getD 3548 dflt) && connCheck (level13.getD 3548 dflt) &&
    !graphPlanarDecision (level13.getD 3548 dflt)) = true := by
  decide +kernel

theorem props13_3549 : (graphEndpointDecision (level13.getD 3549 dflt) && connCheck (level13.getD 3549 dflt) &&
    !graphPlanarDecision (level13.getD 3549 dflt)) = true := by
  decide +kernel

theorem props13_chunk354 : ∀ i ∈ List.range' 3540 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 3540 ∨ i = 3541 ∨ i = 3542 ∨ i = 3543 ∨ i = 3544 ∨ i = 3545 ∨ i = 3546 ∨ i = 3547 ∨ i = 3548 ∨ i = 3549 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_3540, props13_3541, props13_3542, props13_3543, props13_3544, props13_3545, props13_3546, props13_3547, props13_3548, props13_3549]

end SymPlGH.Paper.Census
