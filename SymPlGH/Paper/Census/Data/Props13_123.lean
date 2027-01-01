module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_1230 : (graphEndpointDecision (level13.getD 1230 dflt) && connCheck (level13.getD 1230 dflt) &&
    !graphPlanarDecision (level13.getD 1230 dflt)) = true := by
  decide +kernel

theorem props13_1231 : (graphEndpointDecision (level13.getD 1231 dflt) && connCheck (level13.getD 1231 dflt) &&
    !graphPlanarDecision (level13.getD 1231 dflt)) = true := by
  decide +kernel

theorem props13_1232 : (graphEndpointDecision (level13.getD 1232 dflt) && connCheck (level13.getD 1232 dflt) &&
    !graphPlanarDecision (level13.getD 1232 dflt)) = true := by
  decide +kernel

theorem props13_1233 : (graphEndpointDecision (level13.getD 1233 dflt) && connCheck (level13.getD 1233 dflt) &&
    !graphPlanarDecision (level13.getD 1233 dflt)) = true := by
  decide +kernel

theorem props13_1234 : (graphEndpointDecision (level13.getD 1234 dflt) && connCheck (level13.getD 1234 dflt) &&
    !graphPlanarDecision (level13.getD 1234 dflt)) = true := by
  decide +kernel

theorem props13_1235 : (graphEndpointDecision (level13.getD 1235 dflt) && connCheck (level13.getD 1235 dflt) &&
    !graphPlanarDecision (level13.getD 1235 dflt)) = true := by
  decide +kernel

theorem props13_1236 : (graphEndpointDecision (level13.getD 1236 dflt) && connCheck (level13.getD 1236 dflt) &&
    !graphPlanarDecision (level13.getD 1236 dflt)) = true := by
  decide +kernel

theorem props13_1237 : (graphEndpointDecision (level13.getD 1237 dflt) && connCheck (level13.getD 1237 dflt) &&
    !graphPlanarDecision (level13.getD 1237 dflt)) = true := by
  decide +kernel

theorem props13_1238 : (graphEndpointDecision (level13.getD 1238 dflt) && connCheck (level13.getD 1238 dflt) &&
    !graphPlanarDecision (level13.getD 1238 dflt)) = true := by
  decide +kernel

theorem props13_1239 : (graphEndpointDecision (level13.getD 1239 dflt) && connCheck (level13.getD 1239 dflt) &&
    !graphPlanarDecision (level13.getD 1239 dflt)) = true := by
  decide +kernel

theorem props13_chunk123 : ∀ i ∈ List.range' 1230 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 1230 ∨ i = 1231 ∨ i = 1232 ∨ i = 1233 ∨ i = 1234 ∨ i = 1235 ∨ i = 1236 ∨ i = 1237 ∨ i = 1238 ∨ i = 1239 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_1230, props13_1231, props13_1232, props13_1233, props13_1234, props13_1235, props13_1236, props13_1237, props13_1238, props13_1239]

end SymPlGH.Paper.Census
