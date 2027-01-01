module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_4260 : (graphEndpointDecision (level13.getD 4260 dflt) && connCheck (level13.getD 4260 dflt) &&
    !graphPlanarDecision (level13.getD 4260 dflt)) = true := by
  decide +kernel

theorem props13_4261 : (graphEndpointDecision (level13.getD 4261 dflt) && connCheck (level13.getD 4261 dflt) &&
    !graphPlanarDecision (level13.getD 4261 dflt)) = true := by
  decide +kernel

theorem props13_4262 : (graphEndpointDecision (level13.getD 4262 dflt) && connCheck (level13.getD 4262 dflt) &&
    !graphPlanarDecision (level13.getD 4262 dflt)) = true := by
  decide +kernel

theorem props13_4263 : (graphEndpointDecision (level13.getD 4263 dflt) && connCheck (level13.getD 4263 dflt) &&
    !graphPlanarDecision (level13.getD 4263 dflt)) = true := by
  decide +kernel

theorem props13_4264 : (graphEndpointDecision (level13.getD 4264 dflt) && connCheck (level13.getD 4264 dflt) &&
    !graphPlanarDecision (level13.getD 4264 dflt)) = true := by
  decide +kernel

theorem props13_4265 : (graphEndpointDecision (level13.getD 4265 dflt) && connCheck (level13.getD 4265 dflt) &&
    !graphPlanarDecision (level13.getD 4265 dflt)) = true := by
  decide +kernel

theorem props13_4266 : (graphEndpointDecision (level13.getD 4266 dflt) && connCheck (level13.getD 4266 dflt) &&
    !graphPlanarDecision (level13.getD 4266 dflt)) = true := by
  decide +kernel

theorem props13_4267 : (graphEndpointDecision (level13.getD 4267 dflt) && connCheck (level13.getD 4267 dflt) &&
    !graphPlanarDecision (level13.getD 4267 dflt)) = true := by
  decide +kernel

theorem props13_4268 : (graphEndpointDecision (level13.getD 4268 dflt) && connCheck (level13.getD 4268 dflt) &&
    !graphPlanarDecision (level13.getD 4268 dflt)) = true := by
  decide +kernel

theorem props13_4269 : (graphEndpointDecision (level13.getD 4269 dflt) && connCheck (level13.getD 4269 dflt) &&
    !graphPlanarDecision (level13.getD 4269 dflt)) = true := by
  decide +kernel

theorem props13_chunk426 : ∀ i ∈ List.range' 4260 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 4260 ∨ i = 4261 ∨ i = 4262 ∨ i = 4263 ∨ i = 4264 ∨ i = 4265 ∨ i = 4266 ∨ i = 4267 ∨ i = 4268 ∨ i = 4269 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_4260, props13_4261, props13_4262, props13_4263, props13_4264, props13_4265, props13_4266, props13_4267, props13_4268, props13_4269]

end SymPlGH.Paper.Census
