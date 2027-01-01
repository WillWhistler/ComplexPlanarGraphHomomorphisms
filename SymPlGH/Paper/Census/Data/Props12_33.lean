module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props12_330 : (graphEndpointDecision (level12.getD 330 dflt) && connCheck (level12.getD 330 dflt) &&
    !graphPlanarDecision (level12.getD 330 dflt)) = true := by
  decide +kernel

theorem props12_331 : (graphEndpointDecision (level12.getD 331 dflt) && connCheck (level12.getD 331 dflt) &&
    !graphPlanarDecision (level12.getD 331 dflt)) = true := by
  decide +kernel

theorem props12_332 : (graphEndpointDecision (level12.getD 332 dflt) && connCheck (level12.getD 332 dflt) &&
    !graphPlanarDecision (level12.getD 332 dflt)) = true := by
  decide +kernel

theorem props12_333 : (graphEndpointDecision (level12.getD 333 dflt) && connCheck (level12.getD 333 dflt) &&
    !graphPlanarDecision (level12.getD 333 dflt)) = true := by
  decide +kernel

theorem props12_334 : (graphEndpointDecision (level12.getD 334 dflt) && connCheck (level12.getD 334 dflt) &&
    !graphPlanarDecision (level12.getD 334 dflt)) = true := by
  decide +kernel

theorem props12_335 : (graphEndpointDecision (level12.getD 335 dflt) && connCheck (level12.getD 335 dflt) &&
    !graphPlanarDecision (level12.getD 335 dflt)) = true := by
  decide +kernel

theorem props12_336 : (graphEndpointDecision (level12.getD 336 dflt) && connCheck (level12.getD 336 dflt) &&
    !graphPlanarDecision (level12.getD 336 dflt)) = true := by
  decide +kernel

theorem props12_337 : (graphEndpointDecision (level12.getD 337 dflt) && connCheck (level12.getD 337 dflt) &&
    !graphPlanarDecision (level12.getD 337 dflt)) = true := by
  decide +kernel

theorem props12_338 : (graphEndpointDecision (level12.getD 338 dflt) && connCheck (level12.getD 338 dflt) &&
    !graphPlanarDecision (level12.getD 338 dflt)) = true := by
  decide +kernel

theorem props12_339 : (graphEndpointDecision (level12.getD 339 dflt) && connCheck (level12.getD 339 dflt) &&
    !graphPlanarDecision (level12.getD 339 dflt)) = true := by
  decide +kernel

theorem props12_chunk33 : ∀ i ∈ List.range' 330 10, (graphEndpointDecision (level12.getD i dflt) && connCheck (level12.getD i dflt) &&
    !graphPlanarDecision (level12.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 330 ∨ i = 331 ∨ i = 332 ∨ i = 333 ∨ i = 334 ∨ i = 335 ∨ i = 336 ∨ i = 337 ∨ i = 338 ∨ i = 339 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props12_330, props12_331, props12_332, props12_333, props12_334, props12_335, props12_336, props12_337, props12_338, props12_339]

end SymPlGH.Paper.Census
