module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props12_400 : (graphEndpointDecision (level12.getD 400 dflt) && connCheck (level12.getD 400 dflt) &&
    !graphPlanarDecision (level12.getD 400 dflt)) = true := by
  decide +kernel

theorem props12_401 : (graphEndpointDecision (level12.getD 401 dflt) && connCheck (level12.getD 401 dflt) &&
    !graphPlanarDecision (level12.getD 401 dflt)) = true := by
  decide +kernel

theorem props12_402 : (graphEndpointDecision (level12.getD 402 dflt) && connCheck (level12.getD 402 dflt) &&
    !graphPlanarDecision (level12.getD 402 dflt)) = true := by
  decide +kernel

theorem props12_403 : (graphEndpointDecision (level12.getD 403 dflt) && connCheck (level12.getD 403 dflt) &&
    !graphPlanarDecision (level12.getD 403 dflt)) = true := by
  decide +kernel

theorem props12_404 : (graphEndpointDecision (level12.getD 404 dflt) && connCheck (level12.getD 404 dflt) &&
    !graphPlanarDecision (level12.getD 404 dflt)) = true := by
  decide +kernel

theorem props12_405 : (graphEndpointDecision (level12.getD 405 dflt) && connCheck (level12.getD 405 dflt) &&
    !graphPlanarDecision (level12.getD 405 dflt)) = true := by
  decide +kernel

theorem props12_406 : (graphEndpointDecision (level12.getD 406 dflt) && connCheck (level12.getD 406 dflt) &&
    !graphPlanarDecision (level12.getD 406 dflt)) = true := by
  decide +kernel

theorem props12_407 : (graphEndpointDecision (level12.getD 407 dflt) && connCheck (level12.getD 407 dflt) &&
    !graphPlanarDecision (level12.getD 407 dflt)) = true := by
  decide +kernel

theorem props12_408 : (graphEndpointDecision (level12.getD 408 dflt) && connCheck (level12.getD 408 dflt) &&
    !graphPlanarDecision (level12.getD 408 dflt)) = true := by
  decide +kernel

theorem props12_409 : (graphEndpointDecision (level12.getD 409 dflt) && connCheck (level12.getD 409 dflt) &&
    !graphPlanarDecision (level12.getD 409 dflt)) = true := by
  decide +kernel

theorem props12_chunk40 : ∀ i ∈ List.range' 400 10, (graphEndpointDecision (level12.getD i dflt) && connCheck (level12.getD i dflt) &&
    !graphPlanarDecision (level12.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 400 ∨ i = 401 ∨ i = 402 ∨ i = 403 ∨ i = 404 ∨ i = 405 ∨ i = 406 ∨ i = 407 ∨ i = 408 ∨ i = 409 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props12_400, props12_401, props12_402, props12_403, props12_404, props12_405, props12_406, props12_407, props12_408, props12_409]

end SymPlGH.Paper.Census
