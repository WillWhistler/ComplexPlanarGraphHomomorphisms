module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_350 : (graphEndpointDecision (level13.getD 350 dflt) && connCheck (level13.getD 350 dflt) &&
    !graphPlanarDecision (level13.getD 350 dflt)) = true := by
  decide +kernel

theorem props13_351 : (graphEndpointDecision (level13.getD 351 dflt) && connCheck (level13.getD 351 dflt) &&
    !graphPlanarDecision (level13.getD 351 dflt)) = true := by
  decide +kernel

theorem props13_352 : (graphEndpointDecision (level13.getD 352 dflt) && connCheck (level13.getD 352 dflt) &&
    !graphPlanarDecision (level13.getD 352 dflt)) = true := by
  decide +kernel

theorem props13_353 : (graphEndpointDecision (level13.getD 353 dflt) && connCheck (level13.getD 353 dflt) &&
    !graphPlanarDecision (level13.getD 353 dflt)) = true := by
  decide +kernel

theorem props13_354 : (graphEndpointDecision (level13.getD 354 dflt) && connCheck (level13.getD 354 dflt) &&
    !graphPlanarDecision (level13.getD 354 dflt)) = true := by
  decide +kernel

theorem props13_355 : (graphEndpointDecision (level13.getD 355 dflt) && connCheck (level13.getD 355 dflt) &&
    !graphPlanarDecision (level13.getD 355 dflt)) = true := by
  decide +kernel

theorem props13_356 : (graphEndpointDecision (level13.getD 356 dflt) && connCheck (level13.getD 356 dflt) &&
    !graphPlanarDecision (level13.getD 356 dflt)) = true := by
  decide +kernel

theorem props13_357 : (graphEndpointDecision (level13.getD 357 dflt) && connCheck (level13.getD 357 dflt) &&
    !graphPlanarDecision (level13.getD 357 dflt)) = true := by
  decide +kernel

theorem props13_358 : (graphEndpointDecision (level13.getD 358 dflt) && connCheck (level13.getD 358 dflt) &&
    !graphPlanarDecision (level13.getD 358 dflt)) = true := by
  decide +kernel

theorem props13_359 : (graphEndpointDecision (level13.getD 359 dflt) && connCheck (level13.getD 359 dflt) &&
    !graphPlanarDecision (level13.getD 359 dflt)) = true := by
  decide +kernel

theorem props13_chunk35 : ∀ i ∈ List.range' 350 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 350 ∨ i = 351 ∨ i = 352 ∨ i = 353 ∨ i = 354 ∨ i = 355 ∨ i = 356 ∨ i = 357 ∨ i = 358 ∨ i = 359 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_350, props13_351, props13_352, props13_353, props13_354, props13_355, props13_356, props13_357, props13_358, props13_359]

end SymPlGH.Paper.Census
