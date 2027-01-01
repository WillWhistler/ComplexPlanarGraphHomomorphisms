module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_3440 : (graphEndpointDecision (level13.getD 3440 dflt) && connCheck (level13.getD 3440 dflt) &&
    !graphPlanarDecision (level13.getD 3440 dflt)) = true := by
  decide +kernel

theorem props13_3441 : (graphEndpointDecision (level13.getD 3441 dflt) && connCheck (level13.getD 3441 dflt) &&
    !graphPlanarDecision (level13.getD 3441 dflt)) = true := by
  decide +kernel

theorem props13_3442 : (graphEndpointDecision (level13.getD 3442 dflt) && connCheck (level13.getD 3442 dflt) &&
    !graphPlanarDecision (level13.getD 3442 dflt)) = true := by
  decide +kernel

theorem props13_3443 : (graphEndpointDecision (level13.getD 3443 dflt) && connCheck (level13.getD 3443 dflt) &&
    !graphPlanarDecision (level13.getD 3443 dflt)) = true := by
  decide +kernel

theorem props13_3444 : (graphEndpointDecision (level13.getD 3444 dflt) && connCheck (level13.getD 3444 dflt) &&
    !graphPlanarDecision (level13.getD 3444 dflt)) = true := by
  decide +kernel

theorem props13_3445 : (graphEndpointDecision (level13.getD 3445 dflt) && connCheck (level13.getD 3445 dflt) &&
    !graphPlanarDecision (level13.getD 3445 dflt)) = true := by
  decide +kernel

theorem props13_3446 : (graphEndpointDecision (level13.getD 3446 dflt) && connCheck (level13.getD 3446 dflt) &&
    !graphPlanarDecision (level13.getD 3446 dflt)) = true := by
  decide +kernel

theorem props13_3447 : (graphEndpointDecision (level13.getD 3447 dflt) && connCheck (level13.getD 3447 dflt) &&
    !graphPlanarDecision (level13.getD 3447 dflt)) = true := by
  decide +kernel

theorem props13_3448 : (graphEndpointDecision (level13.getD 3448 dflt) && connCheck (level13.getD 3448 dflt) &&
    !graphPlanarDecision (level13.getD 3448 dflt)) = true := by
  decide +kernel

theorem props13_3449 : (graphEndpointDecision (level13.getD 3449 dflt) && connCheck (level13.getD 3449 dflt) &&
    !graphPlanarDecision (level13.getD 3449 dflt)) = true := by
  decide +kernel

theorem props13_chunk344 : ∀ i ∈ List.range' 3440 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 3440 ∨ i = 3441 ∨ i = 3442 ∨ i = 3443 ∨ i = 3444 ∨ i = 3445 ∨ i = 3446 ∨ i = 3447 ∨ i = 3448 ∨ i = 3449 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_3440, props13_3441, props13_3442, props13_3443, props13_3444, props13_3445, props13_3446, props13_3447, props13_3448, props13_3449]

end SymPlGH.Paper.Census
