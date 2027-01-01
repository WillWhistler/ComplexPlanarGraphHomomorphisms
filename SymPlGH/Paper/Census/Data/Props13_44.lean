module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_440 : (graphEndpointDecision (level13.getD 440 dflt) && connCheck (level13.getD 440 dflt) &&
    !graphPlanarDecision (level13.getD 440 dflt)) = true := by
  decide +kernel

theorem props13_441 : (graphEndpointDecision (level13.getD 441 dflt) && connCheck (level13.getD 441 dflt) &&
    !graphPlanarDecision (level13.getD 441 dflt)) = true := by
  decide +kernel

theorem props13_442 : (graphEndpointDecision (level13.getD 442 dflt) && connCheck (level13.getD 442 dflt) &&
    !graphPlanarDecision (level13.getD 442 dflt)) = true := by
  decide +kernel

theorem props13_443 : (graphEndpointDecision (level13.getD 443 dflt) && connCheck (level13.getD 443 dflt) &&
    !graphPlanarDecision (level13.getD 443 dflt)) = true := by
  decide +kernel

theorem props13_444 : (graphEndpointDecision (level13.getD 444 dflt) && connCheck (level13.getD 444 dflt) &&
    !graphPlanarDecision (level13.getD 444 dflt)) = true := by
  decide +kernel

theorem props13_445 : (graphEndpointDecision (level13.getD 445 dflt) && connCheck (level13.getD 445 dflt) &&
    !graphPlanarDecision (level13.getD 445 dflt)) = true := by
  decide +kernel

theorem props13_446 : (graphEndpointDecision (level13.getD 446 dflt) && connCheck (level13.getD 446 dflt) &&
    !graphPlanarDecision (level13.getD 446 dflt)) = true := by
  decide +kernel

theorem props13_447 : (graphEndpointDecision (level13.getD 447 dflt) && connCheck (level13.getD 447 dflt) &&
    !graphPlanarDecision (level13.getD 447 dflt)) = true := by
  decide +kernel

theorem props13_448 : (graphEndpointDecision (level13.getD 448 dflt) && connCheck (level13.getD 448 dflt) &&
    !graphPlanarDecision (level13.getD 448 dflt)) = true := by
  decide +kernel

theorem props13_449 : (graphEndpointDecision (level13.getD 449 dflt) && connCheck (level13.getD 449 dflt) &&
    !graphPlanarDecision (level13.getD 449 dflt)) = true := by
  decide +kernel

theorem props13_chunk44 : ∀ i ∈ List.range' 440 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 440 ∨ i = 441 ∨ i = 442 ∨ i = 443 ∨ i = 444 ∨ i = 445 ∨ i = 446 ∨ i = 447 ∨ i = 448 ∨ i = 449 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_440, props13_441, props13_442, props13_443, props13_444, props13_445, props13_446, props13_447, props13_448, props13_449]

end SymPlGH.Paper.Census
