module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_3380 : (graphEndpointDecision (level13.getD 3380 dflt) && connCheck (level13.getD 3380 dflt) &&
    !graphPlanarDecision (level13.getD 3380 dflt)) = true := by
  decide +kernel

theorem props13_3381 : (graphEndpointDecision (level13.getD 3381 dflt) && connCheck (level13.getD 3381 dflt) &&
    !graphPlanarDecision (level13.getD 3381 dflt)) = true := by
  decide +kernel

theorem props13_3382 : (graphEndpointDecision (level13.getD 3382 dflt) && connCheck (level13.getD 3382 dflt) &&
    !graphPlanarDecision (level13.getD 3382 dflt)) = true := by
  decide +kernel

theorem props13_3383 : (graphEndpointDecision (level13.getD 3383 dflt) && connCheck (level13.getD 3383 dflt) &&
    !graphPlanarDecision (level13.getD 3383 dflt)) = true := by
  decide +kernel

theorem props13_3384 : (graphEndpointDecision (level13.getD 3384 dflt) && connCheck (level13.getD 3384 dflt) &&
    !graphPlanarDecision (level13.getD 3384 dflt)) = true := by
  decide +kernel

theorem props13_3385 : (graphEndpointDecision (level13.getD 3385 dflt) && connCheck (level13.getD 3385 dflt) &&
    !graphPlanarDecision (level13.getD 3385 dflt)) = true := by
  decide +kernel

theorem props13_3386 : (graphEndpointDecision (level13.getD 3386 dflt) && connCheck (level13.getD 3386 dflt) &&
    !graphPlanarDecision (level13.getD 3386 dflt)) = true := by
  decide +kernel

theorem props13_3387 : (graphEndpointDecision (level13.getD 3387 dflt) && connCheck (level13.getD 3387 dflt) &&
    !graphPlanarDecision (level13.getD 3387 dflt)) = true := by
  decide +kernel

theorem props13_3388 : (graphEndpointDecision (level13.getD 3388 dflt) && connCheck (level13.getD 3388 dflt) &&
    !graphPlanarDecision (level13.getD 3388 dflt)) = true := by
  decide +kernel

theorem props13_3389 : (graphEndpointDecision (level13.getD 3389 dflt) && connCheck (level13.getD 3389 dflt) &&
    !graphPlanarDecision (level13.getD 3389 dflt)) = true := by
  decide +kernel

theorem props13_chunk338 : ∀ i ∈ List.range' 3380 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 3380 ∨ i = 3381 ∨ i = 3382 ∨ i = 3383 ∨ i = 3384 ∨ i = 3385 ∨ i = 3386 ∨ i = 3387 ∨ i = 3388 ∨ i = 3389 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_3380, props13_3381, props13_3382, props13_3383, props13_3384, props13_3385, props13_3386, props13_3387, props13_3388, props13_3389]

end SymPlGH.Paper.Census
