module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_280 : (graphEndpointDecision (level13.getD 280 dflt) && connCheck (level13.getD 280 dflt) &&
    !graphPlanarDecision (level13.getD 280 dflt)) = true := by
  decide +kernel

theorem props13_281 : (graphEndpointDecision (level13.getD 281 dflt) && connCheck (level13.getD 281 dflt) &&
    !graphPlanarDecision (level13.getD 281 dflt)) = true := by
  decide +kernel

theorem props13_282 : (graphEndpointDecision (level13.getD 282 dflt) && connCheck (level13.getD 282 dflt) &&
    !graphPlanarDecision (level13.getD 282 dflt)) = true := by
  decide +kernel

theorem props13_283 : (graphEndpointDecision (level13.getD 283 dflt) && connCheck (level13.getD 283 dflt) &&
    !graphPlanarDecision (level13.getD 283 dflt)) = true := by
  decide +kernel

theorem props13_284 : (graphEndpointDecision (level13.getD 284 dflt) && connCheck (level13.getD 284 dflt) &&
    !graphPlanarDecision (level13.getD 284 dflt)) = true := by
  decide +kernel

theorem props13_285 : (graphEndpointDecision (level13.getD 285 dflt) && connCheck (level13.getD 285 dflt) &&
    !graphPlanarDecision (level13.getD 285 dflt)) = true := by
  decide +kernel

theorem props13_286 : (graphEndpointDecision (level13.getD 286 dflt) && connCheck (level13.getD 286 dflt) &&
    !graphPlanarDecision (level13.getD 286 dflt)) = true := by
  decide +kernel

theorem props13_287 : (graphEndpointDecision (level13.getD 287 dflt) && connCheck (level13.getD 287 dflt) &&
    !graphPlanarDecision (level13.getD 287 dflt)) = true := by
  decide +kernel

theorem props13_288 : (graphEndpointDecision (level13.getD 288 dflt) && connCheck (level13.getD 288 dflt) &&
    !graphPlanarDecision (level13.getD 288 dflt)) = true := by
  decide +kernel

theorem props13_289 : (graphEndpointDecision (level13.getD 289 dflt) && connCheck (level13.getD 289 dflt) &&
    !graphPlanarDecision (level13.getD 289 dflt)) = true := by
  decide +kernel

theorem props13_chunk28 : ∀ i ∈ List.range' 280 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 280 ∨ i = 281 ∨ i = 282 ∨ i = 283 ∨ i = 284 ∨ i = 285 ∨ i = 286 ∨ i = 287 ∨ i = 288 ∨ i = 289 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_280, props13_281, props13_282, props13_283, props13_284, props13_285, props13_286, props13_287, props13_288, props13_289]

end SymPlGH.Paper.Census
