module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_310 : (graphEndpointDecision (level13.getD 310 dflt) && connCheck (level13.getD 310 dflt) &&
    !graphPlanarDecision (level13.getD 310 dflt)) = true := by
  decide +kernel

theorem props13_311 : (graphEndpointDecision (level13.getD 311 dflt) && connCheck (level13.getD 311 dflt) &&
    !graphPlanarDecision (level13.getD 311 dflt)) = true := by
  decide +kernel

theorem props13_312 : (graphEndpointDecision (level13.getD 312 dflt) && connCheck (level13.getD 312 dflt) &&
    !graphPlanarDecision (level13.getD 312 dflt)) = true := by
  decide +kernel

theorem props13_313 : (graphEndpointDecision (level13.getD 313 dflt) && connCheck (level13.getD 313 dflt) &&
    !graphPlanarDecision (level13.getD 313 dflt)) = true := by
  decide +kernel

theorem props13_314 : (graphEndpointDecision (level13.getD 314 dflt) && connCheck (level13.getD 314 dflt) &&
    !graphPlanarDecision (level13.getD 314 dflt)) = true := by
  decide +kernel

theorem props13_315 : (graphEndpointDecision (level13.getD 315 dflt) && connCheck (level13.getD 315 dflt) &&
    !graphPlanarDecision (level13.getD 315 dflt)) = true := by
  decide +kernel

theorem props13_316 : (graphEndpointDecision (level13.getD 316 dflt) && connCheck (level13.getD 316 dflt) &&
    !graphPlanarDecision (level13.getD 316 dflt)) = true := by
  decide +kernel

theorem props13_317 : (graphEndpointDecision (level13.getD 317 dflt) && connCheck (level13.getD 317 dflt) &&
    !graphPlanarDecision (level13.getD 317 dflt)) = true := by
  decide +kernel

theorem props13_318 : (graphEndpointDecision (level13.getD 318 dflt) && connCheck (level13.getD 318 dflt) &&
    !graphPlanarDecision (level13.getD 318 dflt)) = true := by
  decide +kernel

theorem props13_319 : (graphEndpointDecision (level13.getD 319 dflt) && connCheck (level13.getD 319 dflt) &&
    !graphPlanarDecision (level13.getD 319 dflt)) = true := by
  decide +kernel

theorem props13_chunk31 : ∀ i ∈ List.range' 310 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 310 ∨ i = 311 ∨ i = 312 ∨ i = 313 ∨ i = 314 ∨ i = 315 ∨ i = 316 ∨ i = 317 ∨ i = 318 ∨ i = 319 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_310, props13_311, props13_312, props13_313, props13_314, props13_315, props13_316, props13_317, props13_318, props13_319]

end SymPlGH.Paper.Census
