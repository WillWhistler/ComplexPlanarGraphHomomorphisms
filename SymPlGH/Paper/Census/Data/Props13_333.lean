module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_3330 : (graphEndpointDecision (level13.getD 3330 dflt) && connCheck (level13.getD 3330 dflt) &&
    !graphPlanarDecision (level13.getD 3330 dflt)) = true := by
  decide +kernel

theorem props13_3331 : (graphEndpointDecision (level13.getD 3331 dflt) && connCheck (level13.getD 3331 dflt) &&
    !graphPlanarDecision (level13.getD 3331 dflt)) = true := by
  decide +kernel

theorem props13_3332 : (graphEndpointDecision (level13.getD 3332 dflt) && connCheck (level13.getD 3332 dflt) &&
    !graphPlanarDecision (level13.getD 3332 dflt)) = true := by
  decide +kernel

theorem props13_3333 : (graphEndpointDecision (level13.getD 3333 dflt) && connCheck (level13.getD 3333 dflt) &&
    !graphPlanarDecision (level13.getD 3333 dflt)) = true := by
  decide +kernel

theorem props13_3334 : (graphEndpointDecision (level13.getD 3334 dflt) && connCheck (level13.getD 3334 dflt) &&
    !graphPlanarDecision (level13.getD 3334 dflt)) = true := by
  decide +kernel

theorem props13_3335 : (graphEndpointDecision (level13.getD 3335 dflt) && connCheck (level13.getD 3335 dflt) &&
    !graphPlanarDecision (level13.getD 3335 dflt)) = true := by
  decide +kernel

theorem props13_3336 : (graphEndpointDecision (level13.getD 3336 dflt) && connCheck (level13.getD 3336 dflt) &&
    !graphPlanarDecision (level13.getD 3336 dflt)) = true := by
  decide +kernel

theorem props13_3337 : (graphEndpointDecision (level13.getD 3337 dflt) && connCheck (level13.getD 3337 dflt) &&
    !graphPlanarDecision (level13.getD 3337 dflt)) = true := by
  decide +kernel

theorem props13_3338 : (graphEndpointDecision (level13.getD 3338 dflt) && connCheck (level13.getD 3338 dflt) &&
    !graphPlanarDecision (level13.getD 3338 dflt)) = true := by
  decide +kernel

theorem props13_3339 : (graphEndpointDecision (level13.getD 3339 dflt) && connCheck (level13.getD 3339 dflt) &&
    !graphPlanarDecision (level13.getD 3339 dflt)) = true := by
  decide +kernel

theorem props13_chunk333 : ∀ i ∈ List.range' 3330 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 3330 ∨ i = 3331 ∨ i = 3332 ∨ i = 3333 ∨ i = 3334 ∨ i = 3335 ∨ i = 3336 ∨ i = 3337 ∨ i = 3338 ∨ i = 3339 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_3330, props13_3331, props13_3332, props13_3333, props13_3334, props13_3335, props13_3336, props13_3337, props13_3338, props13_3339]

end SymPlGH.Paper.Census
