module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props12_270 : (graphEndpointDecision (level12.getD 270 dflt) && connCheck (level12.getD 270 dflt) &&
    !graphPlanarDecision (level12.getD 270 dflt)) = true := by
  decide +kernel

theorem props12_271 : (graphEndpointDecision (level12.getD 271 dflt) && connCheck (level12.getD 271 dflt) &&
    !graphPlanarDecision (level12.getD 271 dflt)) = true := by
  decide +kernel

theorem props12_272 : (graphEndpointDecision (level12.getD 272 dflt) && connCheck (level12.getD 272 dflt) &&
    !graphPlanarDecision (level12.getD 272 dflt)) = true := by
  decide +kernel

theorem props12_273 : (graphEndpointDecision (level12.getD 273 dflt) && connCheck (level12.getD 273 dflt) &&
    !graphPlanarDecision (level12.getD 273 dflt)) = true := by
  decide +kernel

theorem props12_274 : (graphEndpointDecision (level12.getD 274 dflt) && connCheck (level12.getD 274 dflt) &&
    !graphPlanarDecision (level12.getD 274 dflt)) = true := by
  decide +kernel

theorem props12_275 : (graphEndpointDecision (level12.getD 275 dflt) && connCheck (level12.getD 275 dflt) &&
    !graphPlanarDecision (level12.getD 275 dflt)) = true := by
  decide +kernel

theorem props12_276 : (graphEndpointDecision (level12.getD 276 dflt) && connCheck (level12.getD 276 dflt) &&
    !graphPlanarDecision (level12.getD 276 dflt)) = true := by
  decide +kernel

theorem props12_277 : (graphEndpointDecision (level12.getD 277 dflt) && connCheck (level12.getD 277 dflt) &&
    !graphPlanarDecision (level12.getD 277 dflt)) = true := by
  decide +kernel

theorem props12_278 : (graphEndpointDecision (level12.getD 278 dflt) && connCheck (level12.getD 278 dflt) &&
    !graphPlanarDecision (level12.getD 278 dflt)) = true := by
  decide +kernel

theorem props12_279 : (graphEndpointDecision (level12.getD 279 dflt) && connCheck (level12.getD 279 dflt) &&
    !graphPlanarDecision (level12.getD 279 dflt)) = true := by
  decide +kernel

theorem props12_chunk27 : ∀ i ∈ List.range' 270 10, (graphEndpointDecision (level12.getD i dflt) && connCheck (level12.getD i dflt) &&
    !graphPlanarDecision (level12.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 270 ∨ i = 271 ∨ i = 272 ∨ i = 273 ∨ i = 274 ∨ i = 275 ∨ i = 276 ∨ i = 277 ∨ i = 278 ∨ i = 279 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props12_270, props12_271, props12_272, props12_273, props12_274, props12_275, props12_276, props12_277, props12_278, props12_279]

end SymPlGH.Paper.Census
