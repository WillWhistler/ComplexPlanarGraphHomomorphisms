module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_4270 : (graphEndpointDecision (level13.getD 4270 dflt) && connCheck (level13.getD 4270 dflt) &&
    !graphPlanarDecision (level13.getD 4270 dflt)) = true := by
  decide +kernel

theorem props13_4271 : (graphEndpointDecision (level13.getD 4271 dflt) && connCheck (level13.getD 4271 dflt) &&
    !graphPlanarDecision (level13.getD 4271 dflt)) = true := by
  decide +kernel

theorem props13_4272 : (graphEndpointDecision (level13.getD 4272 dflt) && connCheck (level13.getD 4272 dflt) &&
    !graphPlanarDecision (level13.getD 4272 dflt)) = true := by
  decide +kernel

theorem props13_4273 : (graphEndpointDecision (level13.getD 4273 dflt) && connCheck (level13.getD 4273 dflt) &&
    !graphPlanarDecision (level13.getD 4273 dflt)) = true := by
  decide +kernel

theorem props13_4274 : (graphEndpointDecision (level13.getD 4274 dflt) && connCheck (level13.getD 4274 dflt) &&
    !graphPlanarDecision (level13.getD 4274 dflt)) = true := by
  decide +kernel

theorem props13_4275 : (graphEndpointDecision (level13.getD 4275 dflt) && connCheck (level13.getD 4275 dflt) &&
    !graphPlanarDecision (level13.getD 4275 dflt)) = true := by
  decide +kernel

theorem props13_4276 : (graphEndpointDecision (level13.getD 4276 dflt) && connCheck (level13.getD 4276 dflt) &&
    !graphPlanarDecision (level13.getD 4276 dflt)) = true := by
  decide +kernel

theorem props13_4277 : (graphEndpointDecision (level13.getD 4277 dflt) && connCheck (level13.getD 4277 dflt) &&
    !graphPlanarDecision (level13.getD 4277 dflt)) = true := by
  decide +kernel

theorem props13_4278 : (graphEndpointDecision (level13.getD 4278 dflt) && connCheck (level13.getD 4278 dflt) &&
    !graphPlanarDecision (level13.getD 4278 dflt)) = true := by
  decide +kernel

theorem props13_4279 : (graphEndpointDecision (level13.getD 4279 dflt) && connCheck (level13.getD 4279 dflt) &&
    !graphPlanarDecision (level13.getD 4279 dflt)) = true := by
  decide +kernel

theorem props13_chunk427 : ∀ i ∈ List.range' 4270 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 4270 ∨ i = 4271 ∨ i = 4272 ∨ i = 4273 ∨ i = 4274 ∨ i = 4275 ∨ i = 4276 ∨ i = 4277 ∨ i = 4278 ∨ i = 4279 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_4270, props13_4271, props13_4272, props13_4273, props13_4274, props13_4275, props13_4276, props13_4277, props13_4278, props13_4279]

end SymPlGH.Paper.Census
