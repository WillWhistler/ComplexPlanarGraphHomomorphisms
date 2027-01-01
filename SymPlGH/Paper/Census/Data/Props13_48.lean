module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_480 : (graphEndpointDecision (level13.getD 480 dflt) && connCheck (level13.getD 480 dflt) &&
    !graphPlanarDecision (level13.getD 480 dflt)) = true := by
  decide +kernel

theorem props13_481 : (graphEndpointDecision (level13.getD 481 dflt) && connCheck (level13.getD 481 dflt) &&
    !graphPlanarDecision (level13.getD 481 dflt)) = true := by
  decide +kernel

theorem props13_482 : (graphEndpointDecision (level13.getD 482 dflt) && connCheck (level13.getD 482 dflt) &&
    !graphPlanarDecision (level13.getD 482 dflt)) = true := by
  decide +kernel

theorem props13_483 : (graphEndpointDecision (level13.getD 483 dflt) && connCheck (level13.getD 483 dflt) &&
    !graphPlanarDecision (level13.getD 483 dflt)) = true := by
  decide +kernel

theorem props13_484 : (graphEndpointDecision (level13.getD 484 dflt) && connCheck (level13.getD 484 dflt) &&
    !graphPlanarDecision (level13.getD 484 dflt)) = true := by
  decide +kernel

theorem props13_485 : (graphEndpointDecision (level13.getD 485 dflt) && connCheck (level13.getD 485 dflt) &&
    !graphPlanarDecision (level13.getD 485 dflt)) = true := by
  decide +kernel

theorem props13_486 : (graphEndpointDecision (level13.getD 486 dflt) && connCheck (level13.getD 486 dflt) &&
    !graphPlanarDecision (level13.getD 486 dflt)) = true := by
  decide +kernel

theorem props13_487 : (graphEndpointDecision (level13.getD 487 dflt) && connCheck (level13.getD 487 dflt) &&
    !graphPlanarDecision (level13.getD 487 dflt)) = true := by
  decide +kernel

theorem props13_488 : (graphEndpointDecision (level13.getD 488 dflt) && connCheck (level13.getD 488 dflt) &&
    !graphPlanarDecision (level13.getD 488 dflt)) = true := by
  decide +kernel

theorem props13_489 : (graphEndpointDecision (level13.getD 489 dflt) && connCheck (level13.getD 489 dflt) &&
    !graphPlanarDecision (level13.getD 489 dflt)) = true := by
  decide +kernel

theorem props13_chunk48 : ∀ i ∈ List.range' 480 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 480 ∨ i = 481 ∨ i = 482 ∨ i = 483 ∨ i = 484 ∨ i = 485 ∨ i = 486 ∨ i = 487 ∨ i = 488 ∨ i = 489 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_480, props13_481, props13_482, props13_483, props13_484, props13_485, props13_486, props13_487, props13_488, props13_489]

end SymPlGH.Paper.Census
