module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_4310 : (graphEndpointDecision (level13.getD 4310 dflt) && connCheck (level13.getD 4310 dflt) &&
    !graphPlanarDecision (level13.getD 4310 dflt)) = true := by
  decide +kernel

theorem props13_4311 : (graphEndpointDecision (level13.getD 4311 dflt) && connCheck (level13.getD 4311 dflt) &&
    !graphPlanarDecision (level13.getD 4311 dflt)) = true := by
  decide +kernel

theorem props13_4312 : (graphEndpointDecision (level13.getD 4312 dflt) && connCheck (level13.getD 4312 dflt) &&
    !graphPlanarDecision (level13.getD 4312 dflt)) = true := by
  decide +kernel

theorem props13_4313 : (graphEndpointDecision (level13.getD 4313 dflt) && connCheck (level13.getD 4313 dflt) &&
    !graphPlanarDecision (level13.getD 4313 dflt)) = true := by
  decide +kernel

theorem props13_4314 : (graphEndpointDecision (level13.getD 4314 dflt) && connCheck (level13.getD 4314 dflt) &&
    !graphPlanarDecision (level13.getD 4314 dflt)) = true := by
  decide +kernel

theorem props13_4315 : (graphEndpointDecision (level13.getD 4315 dflt) && connCheck (level13.getD 4315 dflt) &&
    !graphPlanarDecision (level13.getD 4315 dflt)) = true := by
  decide +kernel

theorem props13_4316 : (graphEndpointDecision (level13.getD 4316 dflt) && connCheck (level13.getD 4316 dflt) &&
    !graphPlanarDecision (level13.getD 4316 dflt)) = true := by
  decide +kernel

theorem props13_4317 : (graphEndpointDecision (level13.getD 4317 dflt) && connCheck (level13.getD 4317 dflt) &&
    !graphPlanarDecision (level13.getD 4317 dflt)) = true := by
  decide +kernel

theorem props13_4318 : (graphEndpointDecision (level13.getD 4318 dflt) && connCheck (level13.getD 4318 dflt) &&
    !graphPlanarDecision (level13.getD 4318 dflt)) = true := by
  decide +kernel

theorem props13_4319 : (graphEndpointDecision (level13.getD 4319 dflt) && connCheck (level13.getD 4319 dflt) &&
    !graphPlanarDecision (level13.getD 4319 dflt)) = true := by
  decide +kernel

theorem props13_chunk431 : ∀ i ∈ List.range' 4310 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 4310 ∨ i = 4311 ∨ i = 4312 ∨ i = 4313 ∨ i = 4314 ∨ i = 4315 ∨ i = 4316 ∨ i = 4317 ∨ i = 4318 ∨ i = 4319 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_4310, props13_4311, props13_4312, props13_4313, props13_4314, props13_4315, props13_4316, props13_4317, props13_4318, props13_4319]

end SymPlGH.Paper.Census
