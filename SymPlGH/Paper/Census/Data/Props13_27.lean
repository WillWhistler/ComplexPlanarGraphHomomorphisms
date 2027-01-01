module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_270 : (graphEndpointDecision (level13.getD 270 dflt) && connCheck (level13.getD 270 dflt) &&
    !graphPlanarDecision (level13.getD 270 dflt)) = true := by
  decide +kernel

theorem props13_271 : (graphEndpointDecision (level13.getD 271 dflt) && connCheck (level13.getD 271 dflt) &&
    !graphPlanarDecision (level13.getD 271 dflt)) = true := by
  decide +kernel

theorem props13_272 : (graphEndpointDecision (level13.getD 272 dflt) && connCheck (level13.getD 272 dflt) &&
    !graphPlanarDecision (level13.getD 272 dflt)) = true := by
  decide +kernel

theorem props13_273 : (graphEndpointDecision (level13.getD 273 dflt) && connCheck (level13.getD 273 dflt) &&
    !graphPlanarDecision (level13.getD 273 dflt)) = true := by
  decide +kernel

theorem props13_274 : (graphEndpointDecision (level13.getD 274 dflt) && connCheck (level13.getD 274 dflt) &&
    !graphPlanarDecision (level13.getD 274 dflt)) = true := by
  decide +kernel

theorem props13_275 : (graphEndpointDecision (level13.getD 275 dflt) && connCheck (level13.getD 275 dflt) &&
    !graphPlanarDecision (level13.getD 275 dflt)) = true := by
  decide +kernel

theorem props13_276 : (graphEndpointDecision (level13.getD 276 dflt) && connCheck (level13.getD 276 dflt) &&
    !graphPlanarDecision (level13.getD 276 dflt)) = true := by
  decide +kernel

theorem props13_277 : (graphEndpointDecision (level13.getD 277 dflt) && connCheck (level13.getD 277 dflt) &&
    !graphPlanarDecision (level13.getD 277 dflt)) = true := by
  decide +kernel

theorem props13_278 : (graphEndpointDecision (level13.getD 278 dflt) && connCheck (level13.getD 278 dflt) &&
    !graphPlanarDecision (level13.getD 278 dflt)) = true := by
  decide +kernel

theorem props13_279 : (graphEndpointDecision (level13.getD 279 dflt) && connCheck (level13.getD 279 dflt) &&
    !graphPlanarDecision (level13.getD 279 dflt)) = true := by
  decide +kernel

theorem props13_chunk27 : ∀ i ∈ List.range' 270 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 270 ∨ i = 271 ∨ i = 272 ∨ i = 273 ∨ i = 274 ∨ i = 275 ∨ i = 276 ∨ i = 277 ∨ i = 278 ∨ i = 279 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_270, props13_271, props13_272, props13_273, props13_274, props13_275, props13_276, props13_277, props13_278, props13_279]

end SymPlGH.Paper.Census
