module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props12_350 : (graphEndpointDecision (level12.getD 350 dflt) && connCheck (level12.getD 350 dflt) &&
    !graphPlanarDecision (level12.getD 350 dflt)) = true := by
  decide +kernel

theorem props12_351 : (graphEndpointDecision (level12.getD 351 dflt) && connCheck (level12.getD 351 dflt) &&
    !graphPlanarDecision (level12.getD 351 dflt)) = true := by
  decide +kernel

theorem props12_352 : (graphEndpointDecision (level12.getD 352 dflt) && connCheck (level12.getD 352 dflt) &&
    !graphPlanarDecision (level12.getD 352 dflt)) = true := by
  decide +kernel

theorem props12_353 : (graphEndpointDecision (level12.getD 353 dflt) && connCheck (level12.getD 353 dflt) &&
    !graphPlanarDecision (level12.getD 353 dflt)) = true := by
  decide +kernel

theorem props12_354 : (graphEndpointDecision (level12.getD 354 dflt) && connCheck (level12.getD 354 dflt) &&
    !graphPlanarDecision (level12.getD 354 dflt)) = true := by
  decide +kernel

theorem props12_355 : (graphEndpointDecision (level12.getD 355 dflt) && connCheck (level12.getD 355 dflt) &&
    !graphPlanarDecision (level12.getD 355 dflt)) = true := by
  decide +kernel

theorem props12_356 : (graphEndpointDecision (level12.getD 356 dflt) && connCheck (level12.getD 356 dflt) &&
    !graphPlanarDecision (level12.getD 356 dflt)) = true := by
  decide +kernel

theorem props12_357 : (graphEndpointDecision (level12.getD 357 dflt) && connCheck (level12.getD 357 dflt) &&
    !graphPlanarDecision (level12.getD 357 dflt)) = true := by
  decide +kernel

theorem props12_358 : (graphEndpointDecision (level12.getD 358 dflt) && connCheck (level12.getD 358 dflt) &&
    !graphPlanarDecision (level12.getD 358 dflt)) = true := by
  decide +kernel

theorem props12_359 : (graphEndpointDecision (level12.getD 359 dflt) && connCheck (level12.getD 359 dflt) &&
    !graphPlanarDecision (level12.getD 359 dflt)) = true := by
  decide +kernel

theorem props12_chunk35 : ∀ i ∈ List.range' 350 10, (graphEndpointDecision (level12.getD i dflt) && connCheck (level12.getD i dflt) &&
    !graphPlanarDecision (level12.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 350 ∨ i = 351 ∨ i = 352 ∨ i = 353 ∨ i = 354 ∨ i = 355 ∨ i = 356 ∨ i = 357 ∨ i = 358 ∨ i = 359 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props12_350, props12_351, props12_352, props12_353, props12_354, props12_355, props12_356, props12_357, props12_358, props12_359]

end SymPlGH.Paper.Census
