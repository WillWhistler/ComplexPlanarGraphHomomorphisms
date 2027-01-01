module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_330 : (graphEndpointDecision (level13.getD 330 dflt) && connCheck (level13.getD 330 dflt) &&
    !graphPlanarDecision (level13.getD 330 dflt)) = true := by
  decide +kernel

theorem props13_331 : (graphEndpointDecision (level13.getD 331 dflt) && connCheck (level13.getD 331 dflt) &&
    !graphPlanarDecision (level13.getD 331 dflt)) = true := by
  decide +kernel

theorem props13_332 : (graphEndpointDecision (level13.getD 332 dflt) && connCheck (level13.getD 332 dflt) &&
    !graphPlanarDecision (level13.getD 332 dflt)) = true := by
  decide +kernel

theorem props13_333 : (graphEndpointDecision (level13.getD 333 dflt) && connCheck (level13.getD 333 dflt) &&
    !graphPlanarDecision (level13.getD 333 dflt)) = true := by
  decide +kernel

theorem props13_334 : (graphEndpointDecision (level13.getD 334 dflt) && connCheck (level13.getD 334 dflt) &&
    !graphPlanarDecision (level13.getD 334 dflt)) = true := by
  decide +kernel

theorem props13_335 : (graphEndpointDecision (level13.getD 335 dflt) && connCheck (level13.getD 335 dflt) &&
    !graphPlanarDecision (level13.getD 335 dflt)) = true := by
  decide +kernel

theorem props13_336 : (graphEndpointDecision (level13.getD 336 dflt) && connCheck (level13.getD 336 dflt) &&
    !graphPlanarDecision (level13.getD 336 dflt)) = true := by
  decide +kernel

theorem props13_337 : (graphEndpointDecision (level13.getD 337 dflt) && connCheck (level13.getD 337 dflt) &&
    !graphPlanarDecision (level13.getD 337 dflt)) = true := by
  decide +kernel

theorem props13_338 : (graphEndpointDecision (level13.getD 338 dflt) && connCheck (level13.getD 338 dflt) &&
    !graphPlanarDecision (level13.getD 338 dflt)) = true := by
  decide +kernel

theorem props13_339 : (graphEndpointDecision (level13.getD 339 dflt) && connCheck (level13.getD 339 dflt) &&
    !graphPlanarDecision (level13.getD 339 dflt)) = true := by
  decide +kernel

theorem props13_chunk33 : ∀ i ∈ List.range' 330 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 330 ∨ i = 331 ∨ i = 332 ∨ i = 333 ∨ i = 334 ∨ i = 335 ∨ i = 336 ∨ i = 337 ∨ i = 338 ∨ i = 339 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_330, props13_331, props13_332, props13_333, props13_334, props13_335, props13_336, props13_337, props13_338, props13_339]

end SymPlGH.Paper.Census
