module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props12_280 : (graphEndpointDecision (level12.getD 280 dflt) && connCheck (level12.getD 280 dflt) &&
    !graphPlanarDecision (level12.getD 280 dflt)) = true := by
  decide +kernel

theorem props12_281 : (graphEndpointDecision (level12.getD 281 dflt) && connCheck (level12.getD 281 dflt) &&
    !graphPlanarDecision (level12.getD 281 dflt)) = true := by
  decide +kernel

theorem props12_282 : (graphEndpointDecision (level12.getD 282 dflt) && connCheck (level12.getD 282 dflt) &&
    !graphPlanarDecision (level12.getD 282 dflt)) = true := by
  decide +kernel

theorem props12_283 : (graphEndpointDecision (level12.getD 283 dflt) && connCheck (level12.getD 283 dflt) &&
    !graphPlanarDecision (level12.getD 283 dflt)) = true := by
  decide +kernel

theorem props12_284 : (graphEndpointDecision (level12.getD 284 dflt) && connCheck (level12.getD 284 dflt) &&
    !graphPlanarDecision (level12.getD 284 dflt)) = true := by
  decide +kernel

theorem props12_285 : (graphEndpointDecision (level12.getD 285 dflt) && connCheck (level12.getD 285 dflt) &&
    !graphPlanarDecision (level12.getD 285 dflt)) = true := by
  decide +kernel

theorem props12_286 : (graphEndpointDecision (level12.getD 286 dflt) && connCheck (level12.getD 286 dflt) &&
    !graphPlanarDecision (level12.getD 286 dflt)) = true := by
  decide +kernel

theorem props12_287 : (graphEndpointDecision (level12.getD 287 dflt) && connCheck (level12.getD 287 dflt) &&
    !graphPlanarDecision (level12.getD 287 dflt)) = true := by
  decide +kernel

theorem props12_288 : (graphEndpointDecision (level12.getD 288 dflt) && connCheck (level12.getD 288 dflt) &&
    !graphPlanarDecision (level12.getD 288 dflt)) = true := by
  decide +kernel

theorem props12_289 : (graphEndpointDecision (level12.getD 289 dflt) && connCheck (level12.getD 289 dflt) &&
    !graphPlanarDecision (level12.getD 289 dflt)) = true := by
  decide +kernel

theorem props12_chunk28 : ∀ i ∈ List.range' 280 10, (graphEndpointDecision (level12.getD i dflt) && connCheck (level12.getD i dflt) &&
    !graphPlanarDecision (level12.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 280 ∨ i = 281 ∨ i = 282 ∨ i = 283 ∨ i = 284 ∨ i = 285 ∨ i = 286 ∨ i = 287 ∨ i = 288 ∨ i = 289 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props12_280, props12_281, props12_282, props12_283, props12_284, props12_285, props12_286, props12_287, props12_288, props12_289]

end SymPlGH.Paper.Census
