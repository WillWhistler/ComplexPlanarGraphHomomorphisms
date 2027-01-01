module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_420 : (graphEndpointDecision (level13.getD 420 dflt) && connCheck (level13.getD 420 dflt) &&
    !graphPlanarDecision (level13.getD 420 dflt)) = true := by
  decide +kernel

theorem props13_421 : (graphEndpointDecision (level13.getD 421 dflt) && connCheck (level13.getD 421 dflt) &&
    !graphPlanarDecision (level13.getD 421 dflt)) = true := by
  decide +kernel

theorem props13_422 : (graphEndpointDecision (level13.getD 422 dflt) && connCheck (level13.getD 422 dflt) &&
    !graphPlanarDecision (level13.getD 422 dflt)) = true := by
  decide +kernel

theorem props13_423 : (graphEndpointDecision (level13.getD 423 dflt) && connCheck (level13.getD 423 dflt) &&
    !graphPlanarDecision (level13.getD 423 dflt)) = true := by
  decide +kernel

theorem props13_424 : (graphEndpointDecision (level13.getD 424 dflt) && connCheck (level13.getD 424 dflt) &&
    !graphPlanarDecision (level13.getD 424 dflt)) = true := by
  decide +kernel

theorem props13_425 : (graphEndpointDecision (level13.getD 425 dflt) && connCheck (level13.getD 425 dflt) &&
    !graphPlanarDecision (level13.getD 425 dflt)) = true := by
  decide +kernel

theorem props13_426 : (graphEndpointDecision (level13.getD 426 dflt) && connCheck (level13.getD 426 dflt) &&
    !graphPlanarDecision (level13.getD 426 dflt)) = true := by
  decide +kernel

theorem props13_427 : (graphEndpointDecision (level13.getD 427 dflt) && connCheck (level13.getD 427 dflt) &&
    !graphPlanarDecision (level13.getD 427 dflt)) = true := by
  decide +kernel

theorem props13_428 : (graphEndpointDecision (level13.getD 428 dflt) && connCheck (level13.getD 428 dflt) &&
    !graphPlanarDecision (level13.getD 428 dflt)) = true := by
  decide +kernel

theorem props13_429 : (graphEndpointDecision (level13.getD 429 dflt) && connCheck (level13.getD 429 dflt) &&
    !graphPlanarDecision (level13.getD 429 dflt)) = true := by
  decide +kernel

theorem props13_chunk42 : ∀ i ∈ List.range' 420 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 420 ∨ i = 421 ∨ i = 422 ∨ i = 423 ∨ i = 424 ∨ i = 425 ∨ i = 426 ∨ i = 427 ∨ i = 428 ∨ i = 429 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_420, props13_421, props13_422, props13_423, props13_424, props13_425, props13_426, props13_427, props13_428, props13_429]

end SymPlGH.Paper.Census
