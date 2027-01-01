module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props12_320 : (graphEndpointDecision (level12.getD 320 dflt) && connCheck (level12.getD 320 dflt) &&
    !graphPlanarDecision (level12.getD 320 dflt)) = true := by
  decide +kernel

theorem props12_321 : (graphEndpointDecision (level12.getD 321 dflt) && connCheck (level12.getD 321 dflt) &&
    !graphPlanarDecision (level12.getD 321 dflt)) = true := by
  decide +kernel

theorem props12_322 : (graphEndpointDecision (level12.getD 322 dflt) && connCheck (level12.getD 322 dflt) &&
    !graphPlanarDecision (level12.getD 322 dflt)) = true := by
  decide +kernel

theorem props12_323 : (graphEndpointDecision (level12.getD 323 dflt) && connCheck (level12.getD 323 dflt) &&
    !graphPlanarDecision (level12.getD 323 dflt)) = true := by
  decide +kernel

theorem props12_324 : (graphEndpointDecision (level12.getD 324 dflt) && connCheck (level12.getD 324 dflt) &&
    !graphPlanarDecision (level12.getD 324 dflt)) = true := by
  decide +kernel

theorem props12_325 : (graphEndpointDecision (level12.getD 325 dflt) && connCheck (level12.getD 325 dflt) &&
    !graphPlanarDecision (level12.getD 325 dflt)) = true := by
  decide +kernel

theorem props12_326 : (graphEndpointDecision (level12.getD 326 dflt) && connCheck (level12.getD 326 dflt) &&
    !graphPlanarDecision (level12.getD 326 dflt)) = true := by
  decide +kernel

theorem props12_327 : (graphEndpointDecision (level12.getD 327 dflt) && connCheck (level12.getD 327 dflt) &&
    !graphPlanarDecision (level12.getD 327 dflt)) = true := by
  decide +kernel

theorem props12_328 : (graphEndpointDecision (level12.getD 328 dflt) && connCheck (level12.getD 328 dflt) &&
    !graphPlanarDecision (level12.getD 328 dflt)) = true := by
  decide +kernel

theorem props12_329 : (graphEndpointDecision (level12.getD 329 dflt) && connCheck (level12.getD 329 dflt) &&
    !graphPlanarDecision (level12.getD 329 dflt)) = true := by
  decide +kernel

theorem props12_chunk32 : ∀ i ∈ List.range' 320 10, (graphEndpointDecision (level12.getD i dflt) && connCheck (level12.getD i dflt) &&
    !graphPlanarDecision (level12.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 320 ∨ i = 321 ∨ i = 322 ∨ i = 323 ∨ i = 324 ∨ i = 325 ∨ i = 326 ∨ i = 327 ∨ i = 328 ∨ i = 329 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props12_320, props12_321, props12_322, props12_323, props12_324, props12_325, props12_326, props12_327, props12_328, props12_329]

end SymPlGH.Paper.Census
