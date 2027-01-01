module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_4280 : (graphEndpointDecision (level13.getD 4280 dflt) && connCheck (level13.getD 4280 dflt) &&
    !graphPlanarDecision (level13.getD 4280 dflt)) = true := by
  decide +kernel

theorem props13_4281 : (graphEndpointDecision (level13.getD 4281 dflt) && connCheck (level13.getD 4281 dflt) &&
    !graphPlanarDecision (level13.getD 4281 dflt)) = true := by
  decide +kernel

theorem props13_4282 : (graphEndpointDecision (level13.getD 4282 dflt) && connCheck (level13.getD 4282 dflt) &&
    !graphPlanarDecision (level13.getD 4282 dflt)) = true := by
  decide +kernel

theorem props13_4283 : (graphEndpointDecision (level13.getD 4283 dflt) && connCheck (level13.getD 4283 dflt) &&
    !graphPlanarDecision (level13.getD 4283 dflt)) = true := by
  decide +kernel

theorem props13_4284 : (graphEndpointDecision (level13.getD 4284 dflt) && connCheck (level13.getD 4284 dflt) &&
    !graphPlanarDecision (level13.getD 4284 dflt)) = true := by
  decide +kernel

theorem props13_4285 : (graphEndpointDecision (level13.getD 4285 dflt) && connCheck (level13.getD 4285 dflt) &&
    !graphPlanarDecision (level13.getD 4285 dflt)) = true := by
  decide +kernel

theorem props13_4286 : (graphEndpointDecision (level13.getD 4286 dflt) && connCheck (level13.getD 4286 dflt) &&
    !graphPlanarDecision (level13.getD 4286 dflt)) = true := by
  decide +kernel

theorem props13_4287 : (graphEndpointDecision (level13.getD 4287 dflt) && connCheck (level13.getD 4287 dflt) &&
    !graphPlanarDecision (level13.getD 4287 dflt)) = true := by
  decide +kernel

theorem props13_4288 : (graphEndpointDecision (level13.getD 4288 dflt) && connCheck (level13.getD 4288 dflt) &&
    !graphPlanarDecision (level13.getD 4288 dflt)) = true := by
  decide +kernel

theorem props13_4289 : (graphEndpointDecision (level13.getD 4289 dflt) && connCheck (level13.getD 4289 dflt) &&
    !graphPlanarDecision (level13.getD 4289 dflt)) = true := by
  decide +kernel

theorem props13_chunk428 : ∀ i ∈ List.range' 4280 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 4280 ∨ i = 4281 ∨ i = 4282 ∨ i = 4283 ∨ i = 4284 ∨ i = 4285 ∨ i = 4286 ∨ i = 4287 ∨ i = 4288 ∨ i = 4289 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_4280, props13_4281, props13_4282, props13_4283, props13_4284, props13_4285, props13_4286, props13_4287, props13_4288, props13_4289]

end SymPlGH.Paper.Census
