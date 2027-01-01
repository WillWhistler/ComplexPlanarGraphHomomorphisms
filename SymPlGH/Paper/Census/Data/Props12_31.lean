module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props12_310 : (graphEndpointDecision (level12.getD 310 dflt) && connCheck (level12.getD 310 dflt) &&
    !graphPlanarDecision (level12.getD 310 dflt)) = true := by
  decide +kernel

theorem props12_311 : (graphEndpointDecision (level12.getD 311 dflt) && connCheck (level12.getD 311 dflt) &&
    !graphPlanarDecision (level12.getD 311 dflt)) = true := by
  decide +kernel

theorem props12_312 : (graphEndpointDecision (level12.getD 312 dflt) && connCheck (level12.getD 312 dflt) &&
    !graphPlanarDecision (level12.getD 312 dflt)) = true := by
  decide +kernel

theorem props12_313 : (graphEndpointDecision (level12.getD 313 dflt) && connCheck (level12.getD 313 dflt) &&
    !graphPlanarDecision (level12.getD 313 dflt)) = true := by
  decide +kernel

theorem props12_314 : (graphEndpointDecision (level12.getD 314 dflt) && connCheck (level12.getD 314 dflt) &&
    !graphPlanarDecision (level12.getD 314 dflt)) = true := by
  decide +kernel

theorem props12_315 : (graphEndpointDecision (level12.getD 315 dflt) && connCheck (level12.getD 315 dflt) &&
    !graphPlanarDecision (level12.getD 315 dflt)) = true := by
  decide +kernel

theorem props12_316 : (graphEndpointDecision (level12.getD 316 dflt) && connCheck (level12.getD 316 dflt) &&
    !graphPlanarDecision (level12.getD 316 dflt)) = true := by
  decide +kernel

theorem props12_317 : (graphEndpointDecision (level12.getD 317 dflt) && connCheck (level12.getD 317 dflt) &&
    !graphPlanarDecision (level12.getD 317 dflt)) = true := by
  decide +kernel

theorem props12_318 : (graphEndpointDecision (level12.getD 318 dflt) && connCheck (level12.getD 318 dflt) &&
    !graphPlanarDecision (level12.getD 318 dflt)) = true := by
  decide +kernel

theorem props12_319 : (graphEndpointDecision (level12.getD 319 dflt) && connCheck (level12.getD 319 dflt) &&
    !graphPlanarDecision (level12.getD 319 dflt)) = true := by
  decide +kernel

theorem props12_chunk31 : ∀ i ∈ List.range' 310 10, (graphEndpointDecision (level12.getD i dflt) && connCheck (level12.getD i dflt) &&
    !graphPlanarDecision (level12.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 310 ∨ i = 311 ∨ i = 312 ∨ i = 313 ∨ i = 314 ∨ i = 315 ∨ i = 316 ∨ i = 317 ∨ i = 318 ∨ i = 319 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props12_310, props12_311, props12_312, props12_313, props12_314, props12_315, props12_316, props12_317, props12_318, props12_319]

end SymPlGH.Paper.Census
