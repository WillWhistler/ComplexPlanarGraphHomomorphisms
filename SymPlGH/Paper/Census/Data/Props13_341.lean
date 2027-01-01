module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_3410 : (graphEndpointDecision (level13.getD 3410 dflt) && connCheck (level13.getD 3410 dflt) &&
    !graphPlanarDecision (level13.getD 3410 dflt)) = true := by
  decide +kernel

theorem props13_3411 : (graphEndpointDecision (level13.getD 3411 dflt) && connCheck (level13.getD 3411 dflt) &&
    !graphPlanarDecision (level13.getD 3411 dflt)) = true := by
  decide +kernel

theorem props13_3412 : (graphEndpointDecision (level13.getD 3412 dflt) && connCheck (level13.getD 3412 dflt) &&
    !graphPlanarDecision (level13.getD 3412 dflt)) = true := by
  decide +kernel

theorem props13_3413 : (graphEndpointDecision (level13.getD 3413 dflt) && connCheck (level13.getD 3413 dflt) &&
    !graphPlanarDecision (level13.getD 3413 dflt)) = true := by
  decide +kernel

theorem props13_3414 : (graphEndpointDecision (level13.getD 3414 dflt) && connCheck (level13.getD 3414 dflt) &&
    !graphPlanarDecision (level13.getD 3414 dflt)) = true := by
  decide +kernel

theorem props13_3415 : (graphEndpointDecision (level13.getD 3415 dflt) && connCheck (level13.getD 3415 dflt) &&
    !graphPlanarDecision (level13.getD 3415 dflt)) = true := by
  decide +kernel

theorem props13_3416 : (graphEndpointDecision (level13.getD 3416 dflt) && connCheck (level13.getD 3416 dflt) &&
    !graphPlanarDecision (level13.getD 3416 dflt)) = true := by
  decide +kernel

theorem props13_3417 : (graphEndpointDecision (level13.getD 3417 dflt) && connCheck (level13.getD 3417 dflt) &&
    !graphPlanarDecision (level13.getD 3417 dflt)) = true := by
  decide +kernel

theorem props13_3418 : (graphEndpointDecision (level13.getD 3418 dflt) && connCheck (level13.getD 3418 dflt) &&
    !graphPlanarDecision (level13.getD 3418 dflt)) = true := by
  decide +kernel

theorem props13_3419 : (graphEndpointDecision (level13.getD 3419 dflt) && connCheck (level13.getD 3419 dflt) &&
    !graphPlanarDecision (level13.getD 3419 dflt)) = true := by
  decide +kernel

theorem props13_chunk341 : ∀ i ∈ List.range' 3410 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 3410 ∨ i = 3411 ∨ i = 3412 ∨ i = 3413 ∨ i = 3414 ∨ i = 3415 ∨ i = 3416 ∨ i = 3417 ∨ i = 3418 ∨ i = 3419 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_3410, props13_3411, props13_3412, props13_3413, props13_3414, props13_3415, props13_3416, props13_3417, props13_3418, props13_3419]

end SymPlGH.Paper.Census
