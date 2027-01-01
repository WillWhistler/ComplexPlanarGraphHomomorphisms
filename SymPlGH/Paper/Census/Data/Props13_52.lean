module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_520 : (graphEndpointDecision (level13.getD 520 dflt) && connCheck (level13.getD 520 dflt) &&
    !graphPlanarDecision (level13.getD 520 dflt)) = true := by
  decide +kernel

theorem props13_521 : (graphEndpointDecision (level13.getD 521 dflt) && connCheck (level13.getD 521 dflt) &&
    !graphPlanarDecision (level13.getD 521 dflt)) = true := by
  decide +kernel

theorem props13_522 : (graphEndpointDecision (level13.getD 522 dflt) && connCheck (level13.getD 522 dflt) &&
    !graphPlanarDecision (level13.getD 522 dflt)) = true := by
  decide +kernel

theorem props13_523 : (graphEndpointDecision (level13.getD 523 dflt) && connCheck (level13.getD 523 dflt) &&
    !graphPlanarDecision (level13.getD 523 dflt)) = true := by
  decide +kernel

theorem props13_524 : (graphEndpointDecision (level13.getD 524 dflt) && connCheck (level13.getD 524 dflt) &&
    !graphPlanarDecision (level13.getD 524 dflt)) = true := by
  decide +kernel

theorem props13_525 : (graphEndpointDecision (level13.getD 525 dflt) && connCheck (level13.getD 525 dflt) &&
    !graphPlanarDecision (level13.getD 525 dflt)) = true := by
  decide +kernel

theorem props13_526 : (graphEndpointDecision (level13.getD 526 dflt) && connCheck (level13.getD 526 dflt) &&
    !graphPlanarDecision (level13.getD 526 dflt)) = true := by
  decide +kernel

theorem props13_527 : (graphEndpointDecision (level13.getD 527 dflt) && connCheck (level13.getD 527 dflt) &&
    !graphPlanarDecision (level13.getD 527 dflt)) = true := by
  decide +kernel

theorem props13_528 : (graphEndpointDecision (level13.getD 528 dflt) && connCheck (level13.getD 528 dflt) &&
    !graphPlanarDecision (level13.getD 528 dflt)) = true := by
  decide +kernel

theorem props13_529 : (graphEndpointDecision (level13.getD 529 dflt) && connCheck (level13.getD 529 dflt) &&
    !graphPlanarDecision (level13.getD 529 dflt)) = true := by
  decide +kernel

theorem props13_chunk52 : ∀ i ∈ List.range' 520 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 520 ∨ i = 521 ∨ i = 522 ∨ i = 523 ∨ i = 524 ∨ i = 525 ∨ i = 526 ∨ i = 527 ∨ i = 528 ∨ i = 529 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_520, props13_521, props13_522, props13_523, props13_524, props13_525, props13_526, props13_527, props13_528, props13_529]

end SymPlGH.Paper.Census
