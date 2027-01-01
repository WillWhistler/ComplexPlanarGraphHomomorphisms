module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_3360 : (graphEndpointDecision (level13.getD 3360 dflt) && connCheck (level13.getD 3360 dflt) &&
    !graphPlanarDecision (level13.getD 3360 dflt)) = true := by
  decide +kernel

theorem props13_3361 : (graphEndpointDecision (level13.getD 3361 dflt) && connCheck (level13.getD 3361 dflt) &&
    !graphPlanarDecision (level13.getD 3361 dflt)) = true := by
  decide +kernel

theorem props13_3362 : (graphEndpointDecision (level13.getD 3362 dflt) && connCheck (level13.getD 3362 dflt) &&
    !graphPlanarDecision (level13.getD 3362 dflt)) = true := by
  decide +kernel

theorem props13_3363 : (graphEndpointDecision (level13.getD 3363 dflt) && connCheck (level13.getD 3363 dflt) &&
    !graphPlanarDecision (level13.getD 3363 dflt)) = true := by
  decide +kernel

theorem props13_3364 : (graphEndpointDecision (level13.getD 3364 dflt) && connCheck (level13.getD 3364 dflt) &&
    !graphPlanarDecision (level13.getD 3364 dflt)) = true := by
  decide +kernel

theorem props13_3365 : (graphEndpointDecision (level13.getD 3365 dflt) && connCheck (level13.getD 3365 dflt) &&
    !graphPlanarDecision (level13.getD 3365 dflt)) = true := by
  decide +kernel

theorem props13_3366 : (graphEndpointDecision (level13.getD 3366 dflt) && connCheck (level13.getD 3366 dflt) &&
    !graphPlanarDecision (level13.getD 3366 dflt)) = true := by
  decide +kernel

theorem props13_3367 : (graphEndpointDecision (level13.getD 3367 dflt) && connCheck (level13.getD 3367 dflt) &&
    !graphPlanarDecision (level13.getD 3367 dflt)) = true := by
  decide +kernel

theorem props13_3368 : (graphEndpointDecision (level13.getD 3368 dflt) && connCheck (level13.getD 3368 dflt) &&
    !graphPlanarDecision (level13.getD 3368 dflt)) = true := by
  decide +kernel

theorem props13_3369 : (graphEndpointDecision (level13.getD 3369 dflt) && connCheck (level13.getD 3369 dflt) &&
    !graphPlanarDecision (level13.getD 3369 dflt)) = true := by
  decide +kernel

theorem props13_chunk336 : ∀ i ∈ List.range' 3360 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 3360 ∨ i = 3361 ∨ i = 3362 ∨ i = 3363 ∨ i = 3364 ∨ i = 3365 ∨ i = 3366 ∨ i = 3367 ∨ i = 3368 ∨ i = 3369 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_3360, props13_3361, props13_3362, props13_3363, props13_3364, props13_3365, props13_3366, props13_3367, props13_3368, props13_3369]

end SymPlGH.Paper.Census
