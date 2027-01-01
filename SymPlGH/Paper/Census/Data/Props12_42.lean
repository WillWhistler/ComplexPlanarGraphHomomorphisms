module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props12_420 : (graphEndpointDecision (level12.getD 420 dflt) && connCheck (level12.getD 420 dflt) &&
    !graphPlanarDecision (level12.getD 420 dflt)) = true := by
  decide +kernel

theorem props12_421 : (graphEndpointDecision (level12.getD 421 dflt) && connCheck (level12.getD 421 dflt) &&
    !graphPlanarDecision (level12.getD 421 dflt)) = true := by
  decide +kernel

theorem props12_422 : (graphEndpointDecision (level12.getD 422 dflt) && connCheck (level12.getD 422 dflt) &&
    !graphPlanarDecision (level12.getD 422 dflt)) = true := by
  decide +kernel

theorem props12_423 : (graphEndpointDecision (level12.getD 423 dflt) && connCheck (level12.getD 423 dflt) &&
    !graphPlanarDecision (level12.getD 423 dflt)) = true := by
  decide +kernel

theorem props12_424 : (graphEndpointDecision (level12.getD 424 dflt) && connCheck (level12.getD 424 dflt) &&
    !graphPlanarDecision (level12.getD 424 dflt)) = true := by
  decide +kernel

theorem props12_425 : (graphEndpointDecision (level12.getD 425 dflt) && connCheck (level12.getD 425 dflt) &&
    !graphPlanarDecision (level12.getD 425 dflt)) = true := by
  decide +kernel

theorem props12_426 : (graphEndpointDecision (level12.getD 426 dflt) && connCheck (level12.getD 426 dflt) &&
    !graphPlanarDecision (level12.getD 426 dflt)) = true := by
  decide +kernel

theorem props12_427 : (graphEndpointDecision (level12.getD 427 dflt) && connCheck (level12.getD 427 dflt) &&
    !graphPlanarDecision (level12.getD 427 dflt)) = true := by
  decide +kernel

theorem props12_428 : (graphEndpointDecision (level12.getD 428 dflt) && connCheck (level12.getD 428 dflt) &&
    !graphPlanarDecision (level12.getD 428 dflt)) = true := by
  decide +kernel

theorem props12_429 : (graphEndpointDecision (level12.getD 429 dflt) && connCheck (level12.getD 429 dflt) &&
    !graphPlanarDecision (level12.getD 429 dflt)) = true := by
  decide +kernel

theorem props12_chunk42 : ∀ i ∈ List.range' 420 10, (graphEndpointDecision (level12.getD i dflt) && connCheck (level12.getD i dflt) &&
    !graphPlanarDecision (level12.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 420 ∨ i = 421 ∨ i = 422 ∨ i = 423 ∨ i = 424 ∨ i = 425 ∨ i = 426 ∨ i = 427 ∨ i = 428 ∨ i = 429 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props12_420, props12_421, props12_422, props12_423, props12_424, props12_425, props12_426, props12_427, props12_428, props12_429]

end SymPlGH.Paper.Census
