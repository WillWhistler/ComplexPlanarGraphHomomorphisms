module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_3390 : (graphEndpointDecision (level13.getD 3390 dflt) && connCheck (level13.getD 3390 dflt) &&
    !graphPlanarDecision (level13.getD 3390 dflt)) = true := by
  decide +kernel

theorem props13_3391 : (graphEndpointDecision (level13.getD 3391 dflt) && connCheck (level13.getD 3391 dflt) &&
    !graphPlanarDecision (level13.getD 3391 dflt)) = true := by
  decide +kernel

theorem props13_3392 : (graphEndpointDecision (level13.getD 3392 dflt) && connCheck (level13.getD 3392 dflt) &&
    !graphPlanarDecision (level13.getD 3392 dflt)) = true := by
  decide +kernel

theorem props13_3393 : (graphEndpointDecision (level13.getD 3393 dflt) && connCheck (level13.getD 3393 dflt) &&
    !graphPlanarDecision (level13.getD 3393 dflt)) = true := by
  decide +kernel

theorem props13_3394 : (graphEndpointDecision (level13.getD 3394 dflt) && connCheck (level13.getD 3394 dflt) &&
    !graphPlanarDecision (level13.getD 3394 dflt)) = true := by
  decide +kernel

theorem props13_3395 : (graphEndpointDecision (level13.getD 3395 dflt) && connCheck (level13.getD 3395 dflt) &&
    !graphPlanarDecision (level13.getD 3395 dflt)) = true := by
  decide +kernel

theorem props13_3396 : (graphEndpointDecision (level13.getD 3396 dflt) && connCheck (level13.getD 3396 dflt) &&
    !graphPlanarDecision (level13.getD 3396 dflt)) = true := by
  decide +kernel

theorem props13_3397 : (graphEndpointDecision (level13.getD 3397 dflt) && connCheck (level13.getD 3397 dflt) &&
    !graphPlanarDecision (level13.getD 3397 dflt)) = true := by
  decide +kernel

theorem props13_3398 : (graphEndpointDecision (level13.getD 3398 dflt) && connCheck (level13.getD 3398 dflt) &&
    !graphPlanarDecision (level13.getD 3398 dflt)) = true := by
  decide +kernel

theorem props13_3399 : (graphEndpointDecision (level13.getD 3399 dflt) && connCheck (level13.getD 3399 dflt) &&
    !graphPlanarDecision (level13.getD 3399 dflt)) = true := by
  decide +kernel

theorem props13_chunk339 : ∀ i ∈ List.range' 3390 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 3390 ∨ i = 3391 ∨ i = 3392 ∨ i = 3393 ∨ i = 3394 ∨ i = 3395 ∨ i = 3396 ∨ i = 3397 ∨ i = 3398 ∨ i = 3399 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_3390, props13_3391, props13_3392, props13_3393, props13_3394, props13_3395, props13_3396, props13_3397, props13_3398, props13_3399]

end SymPlGH.Paper.Census
