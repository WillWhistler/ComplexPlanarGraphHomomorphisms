module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_320 : (graphEndpointDecision (level13.getD 320 dflt) && connCheck (level13.getD 320 dflt) &&
    !graphPlanarDecision (level13.getD 320 dflt)) = true := by
  decide +kernel

theorem props13_321 : (graphEndpointDecision (level13.getD 321 dflt) && connCheck (level13.getD 321 dflt) &&
    !graphPlanarDecision (level13.getD 321 dflt)) = true := by
  decide +kernel

theorem props13_322 : (graphEndpointDecision (level13.getD 322 dflt) && connCheck (level13.getD 322 dflt) &&
    !graphPlanarDecision (level13.getD 322 dflt)) = true := by
  decide +kernel

theorem props13_323 : (graphEndpointDecision (level13.getD 323 dflt) && connCheck (level13.getD 323 dflt) &&
    !graphPlanarDecision (level13.getD 323 dflt)) = true := by
  decide +kernel

theorem props13_324 : (graphEndpointDecision (level13.getD 324 dflt) && connCheck (level13.getD 324 dflt) &&
    !graphPlanarDecision (level13.getD 324 dflt)) = true := by
  decide +kernel

theorem props13_325 : (graphEndpointDecision (level13.getD 325 dflt) && connCheck (level13.getD 325 dflt) &&
    !graphPlanarDecision (level13.getD 325 dflt)) = true := by
  decide +kernel

theorem props13_326 : (graphEndpointDecision (level13.getD 326 dflt) && connCheck (level13.getD 326 dflt) &&
    !graphPlanarDecision (level13.getD 326 dflt)) = true := by
  decide +kernel

theorem props13_327 : (graphEndpointDecision (level13.getD 327 dflt) && connCheck (level13.getD 327 dflt) &&
    !graphPlanarDecision (level13.getD 327 dflt)) = true := by
  decide +kernel

theorem props13_328 : (graphEndpointDecision (level13.getD 328 dflt) && connCheck (level13.getD 328 dflt) &&
    !graphPlanarDecision (level13.getD 328 dflt)) = true := by
  decide +kernel

theorem props13_329 : (graphEndpointDecision (level13.getD 329 dflt) && connCheck (level13.getD 329 dflt) &&
    !graphPlanarDecision (level13.getD 329 dflt)) = true := by
  decide +kernel

theorem props13_chunk32 : ∀ i ∈ List.range' 320 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 320 ∨ i = 321 ∨ i = 322 ∨ i = 323 ∨ i = 324 ∨ i = 325 ∨ i = 326 ∨ i = 327 ∨ i = 328 ∨ i = 329 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_320, props13_321, props13_322, props13_323, props13_324, props13_325, props13_326, props13_327, props13_328, props13_329]

end SymPlGH.Paper.Census
