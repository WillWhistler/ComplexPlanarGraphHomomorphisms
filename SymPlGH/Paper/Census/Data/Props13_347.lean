module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_3470 : (graphEndpointDecision (level13.getD 3470 dflt) && connCheck (level13.getD 3470 dflt) &&
    !graphPlanarDecision (level13.getD 3470 dflt)) = true := by
  decide +kernel

theorem props13_3471 : (graphEndpointDecision (level13.getD 3471 dflt) && connCheck (level13.getD 3471 dflt) &&
    !graphPlanarDecision (level13.getD 3471 dflt)) = true := by
  decide +kernel

theorem props13_3472 : (graphEndpointDecision (level13.getD 3472 dflt) && connCheck (level13.getD 3472 dflt) &&
    !graphPlanarDecision (level13.getD 3472 dflt)) = true := by
  decide +kernel

theorem props13_3473 : (graphEndpointDecision (level13.getD 3473 dflt) && connCheck (level13.getD 3473 dflt) &&
    !graphPlanarDecision (level13.getD 3473 dflt)) = true := by
  decide +kernel

theorem props13_3474 : (graphEndpointDecision (level13.getD 3474 dflt) && connCheck (level13.getD 3474 dflt) &&
    !graphPlanarDecision (level13.getD 3474 dflt)) = true := by
  decide +kernel

theorem props13_3475 : (graphEndpointDecision (level13.getD 3475 dflt) && connCheck (level13.getD 3475 dflt) &&
    !graphPlanarDecision (level13.getD 3475 dflt)) = true := by
  decide +kernel

theorem props13_3476 : (graphEndpointDecision (level13.getD 3476 dflt) && connCheck (level13.getD 3476 dflt) &&
    !graphPlanarDecision (level13.getD 3476 dflt)) = true := by
  decide +kernel

theorem props13_3477 : (graphEndpointDecision (level13.getD 3477 dflt) && connCheck (level13.getD 3477 dflt) &&
    !graphPlanarDecision (level13.getD 3477 dflt)) = true := by
  decide +kernel

theorem props13_3478 : (graphEndpointDecision (level13.getD 3478 dflt) && connCheck (level13.getD 3478 dflt) &&
    !graphPlanarDecision (level13.getD 3478 dflt)) = true := by
  decide +kernel

theorem props13_3479 : (graphEndpointDecision (level13.getD 3479 dflt) && connCheck (level13.getD 3479 dflt) &&
    !graphPlanarDecision (level13.getD 3479 dflt)) = true := by
  decide +kernel

theorem props13_chunk347 : ∀ i ∈ List.range' 3470 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 3470 ∨ i = 3471 ∨ i = 3472 ∨ i = 3473 ∨ i = 3474 ∨ i = 3475 ∨ i = 3476 ∨ i = 3477 ∨ i = 3478 ∨ i = 3479 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_3470, props13_3471, props13_3472, props13_3473, props13_3474, props13_3475, props13_3476, props13_3477, props13_3478, props13_3479]

end SymPlGH.Paper.Census
