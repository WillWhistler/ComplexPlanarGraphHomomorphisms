module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_460 : (graphEndpointDecision (level13.getD 460 dflt) && connCheck (level13.getD 460 dflt) &&
    !graphPlanarDecision (level13.getD 460 dflt)) = true := by
  decide +kernel

theorem props13_461 : (graphEndpointDecision (level13.getD 461 dflt) && connCheck (level13.getD 461 dflt) &&
    !graphPlanarDecision (level13.getD 461 dflt)) = true := by
  decide +kernel

theorem props13_462 : (graphEndpointDecision (level13.getD 462 dflt) && connCheck (level13.getD 462 dflt) &&
    !graphPlanarDecision (level13.getD 462 dflt)) = true := by
  decide +kernel

theorem props13_463 : (graphEndpointDecision (level13.getD 463 dflt) && connCheck (level13.getD 463 dflt) &&
    !graphPlanarDecision (level13.getD 463 dflt)) = true := by
  decide +kernel

theorem props13_464 : (graphEndpointDecision (level13.getD 464 dflt) && connCheck (level13.getD 464 dflt) &&
    !graphPlanarDecision (level13.getD 464 dflt)) = true := by
  decide +kernel

theorem props13_465 : (graphEndpointDecision (level13.getD 465 dflt) && connCheck (level13.getD 465 dflt) &&
    !graphPlanarDecision (level13.getD 465 dflt)) = true := by
  decide +kernel

theorem props13_466 : (graphEndpointDecision (level13.getD 466 dflt) && connCheck (level13.getD 466 dflt) &&
    !graphPlanarDecision (level13.getD 466 dflt)) = true := by
  decide +kernel

theorem props13_467 : (graphEndpointDecision (level13.getD 467 dflt) && connCheck (level13.getD 467 dflt) &&
    !graphPlanarDecision (level13.getD 467 dflt)) = true := by
  decide +kernel

theorem props13_468 : (graphEndpointDecision (level13.getD 468 dflt) && connCheck (level13.getD 468 dflt) &&
    !graphPlanarDecision (level13.getD 468 dflt)) = true := by
  decide +kernel

theorem props13_469 : (graphEndpointDecision (level13.getD 469 dflt) && connCheck (level13.getD 469 dflt) &&
    !graphPlanarDecision (level13.getD 469 dflt)) = true := by
  decide +kernel

theorem props13_chunk46 : ∀ i ∈ List.range' 460 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 460 ∨ i = 461 ∨ i = 462 ∨ i = 463 ∨ i = 464 ∨ i = 465 ∨ i = 466 ∨ i = 467 ∨ i = 468 ∨ i = 469 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_460, props13_461, props13_462, props13_463, props13_464, props13_465, props13_466, props13_467, props13_468, props13_469]

end SymPlGH.Paper.Census
