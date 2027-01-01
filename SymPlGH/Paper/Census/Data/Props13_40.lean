module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_400 : (graphEndpointDecision (level13.getD 400 dflt) && connCheck (level13.getD 400 dflt) &&
    !graphPlanarDecision (level13.getD 400 dflt)) = true := by
  decide +kernel

theorem props13_401 : (graphEndpointDecision (level13.getD 401 dflt) && connCheck (level13.getD 401 dflt) &&
    !graphPlanarDecision (level13.getD 401 dflt)) = true := by
  decide +kernel

theorem props13_402 : (graphEndpointDecision (level13.getD 402 dflt) && connCheck (level13.getD 402 dflt) &&
    !graphPlanarDecision (level13.getD 402 dflt)) = true := by
  decide +kernel

theorem props13_403 : (graphEndpointDecision (level13.getD 403 dflt) && connCheck (level13.getD 403 dflt) &&
    !graphPlanarDecision (level13.getD 403 dflt)) = true := by
  decide +kernel

theorem props13_404 : (graphEndpointDecision (level13.getD 404 dflt) && connCheck (level13.getD 404 dflt) &&
    !graphPlanarDecision (level13.getD 404 dflt)) = true := by
  decide +kernel

theorem props13_405 : (graphEndpointDecision (level13.getD 405 dflt) && connCheck (level13.getD 405 dflt) &&
    !graphPlanarDecision (level13.getD 405 dflt)) = true := by
  decide +kernel

theorem props13_406 : (graphEndpointDecision (level13.getD 406 dflt) && connCheck (level13.getD 406 dflt) &&
    !graphPlanarDecision (level13.getD 406 dflt)) = true := by
  decide +kernel

theorem props13_407 : (graphEndpointDecision (level13.getD 407 dflt) && connCheck (level13.getD 407 dflt) &&
    !graphPlanarDecision (level13.getD 407 dflt)) = true := by
  decide +kernel

theorem props13_408 : (graphEndpointDecision (level13.getD 408 dflt) && connCheck (level13.getD 408 dflt) &&
    !graphPlanarDecision (level13.getD 408 dflt)) = true := by
  decide +kernel

theorem props13_409 : (graphEndpointDecision (level13.getD 409 dflt) && connCheck (level13.getD 409 dflt) &&
    !graphPlanarDecision (level13.getD 409 dflt)) = true := by
  decide +kernel

theorem props13_chunk40 : ∀ i ∈ List.range' 400 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 400 ∨ i = 401 ∨ i = 402 ∨ i = 403 ∨ i = 404 ∨ i = 405 ∨ i = 406 ∨ i = 407 ∨ i = 408 ∨ i = 409 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_400, props13_401, props13_402, props13_403, props13_404, props13_405, props13_406, props13_407, props13_408, props13_409]

end SymPlGH.Paper.Census
