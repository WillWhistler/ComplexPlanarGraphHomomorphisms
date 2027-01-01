module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_3460 : (graphEndpointDecision (level13.getD 3460 dflt) && connCheck (level13.getD 3460 dflt) &&
    !graphPlanarDecision (level13.getD 3460 dflt)) = true := by
  decide +kernel

theorem props13_3461 : (graphEndpointDecision (level13.getD 3461 dflt) && connCheck (level13.getD 3461 dflt) &&
    !graphPlanarDecision (level13.getD 3461 dflt)) = true := by
  decide +kernel

theorem props13_3462 : (graphEndpointDecision (level13.getD 3462 dflt) && connCheck (level13.getD 3462 dflt) &&
    !graphPlanarDecision (level13.getD 3462 dflt)) = true := by
  decide +kernel

theorem props13_3463 : (graphEndpointDecision (level13.getD 3463 dflt) && connCheck (level13.getD 3463 dflt) &&
    !graphPlanarDecision (level13.getD 3463 dflt)) = true := by
  decide +kernel

theorem props13_3464 : (graphEndpointDecision (level13.getD 3464 dflt) && connCheck (level13.getD 3464 dflt) &&
    !graphPlanarDecision (level13.getD 3464 dflt)) = true := by
  decide +kernel

theorem props13_3465 : (graphEndpointDecision (level13.getD 3465 dflt) && connCheck (level13.getD 3465 dflt) &&
    !graphPlanarDecision (level13.getD 3465 dflt)) = true := by
  decide +kernel

theorem props13_3466 : (graphEndpointDecision (level13.getD 3466 dflt) && connCheck (level13.getD 3466 dflt) &&
    !graphPlanarDecision (level13.getD 3466 dflt)) = true := by
  decide +kernel

theorem props13_3467 : (graphEndpointDecision (level13.getD 3467 dflt) && connCheck (level13.getD 3467 dflt) &&
    !graphPlanarDecision (level13.getD 3467 dflt)) = true := by
  decide +kernel

theorem props13_3468 : (graphEndpointDecision (level13.getD 3468 dflt) && connCheck (level13.getD 3468 dflt) &&
    !graphPlanarDecision (level13.getD 3468 dflt)) = true := by
  decide +kernel

theorem props13_3469 : (graphEndpointDecision (level13.getD 3469 dflt) && connCheck (level13.getD 3469 dflt) &&
    !graphPlanarDecision (level13.getD 3469 dflt)) = true := by
  decide +kernel

theorem props13_chunk346 : ∀ i ∈ List.range' 3460 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 3460 ∨ i = 3461 ∨ i = 3462 ∨ i = 3463 ∨ i = 3464 ∨ i = 3465 ∨ i = 3466 ∨ i = 3467 ∨ i = 3468 ∨ i = 3469 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_3460, props13_3461, props13_3462, props13_3463, props13_3464, props13_3465, props13_3466, props13_3467, props13_3468, props13_3469]

end SymPlGH.Paper.Census
