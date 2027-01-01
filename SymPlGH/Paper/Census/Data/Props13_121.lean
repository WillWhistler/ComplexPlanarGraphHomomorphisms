module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_1210 : (graphEndpointDecision (level13.getD 1210 dflt) && connCheck (level13.getD 1210 dflt) &&
    !graphPlanarDecision (level13.getD 1210 dflt)) = true := by
  decide +kernel

theorem props13_1211 : (graphEndpointDecision (level13.getD 1211 dflt) && connCheck (level13.getD 1211 dflt) &&
    !graphPlanarDecision (level13.getD 1211 dflt)) = true := by
  decide +kernel

theorem props13_1212 : (graphEndpointDecision (level13.getD 1212 dflt) && connCheck (level13.getD 1212 dflt) &&
    !graphPlanarDecision (level13.getD 1212 dflt)) = true := by
  decide +kernel

theorem props13_1213 : (graphEndpointDecision (level13.getD 1213 dflt) && connCheck (level13.getD 1213 dflt) &&
    !graphPlanarDecision (level13.getD 1213 dflt)) = true := by
  decide +kernel

theorem props13_1214 : (graphEndpointDecision (level13.getD 1214 dflt) && connCheck (level13.getD 1214 dflt) &&
    !graphPlanarDecision (level13.getD 1214 dflt)) = true := by
  decide +kernel

theorem props13_1215 : (graphEndpointDecision (level13.getD 1215 dflt) && connCheck (level13.getD 1215 dflt) &&
    !graphPlanarDecision (level13.getD 1215 dflt)) = true := by
  decide +kernel

theorem props13_1216 : (graphEndpointDecision (level13.getD 1216 dflt) && connCheck (level13.getD 1216 dflt) &&
    !graphPlanarDecision (level13.getD 1216 dflt)) = true := by
  decide +kernel

theorem props13_1217 : (graphEndpointDecision (level13.getD 1217 dflt) && connCheck (level13.getD 1217 dflt) &&
    !graphPlanarDecision (level13.getD 1217 dflt)) = true := by
  decide +kernel

theorem props13_1218 : (graphEndpointDecision (level13.getD 1218 dflt) && connCheck (level13.getD 1218 dflt) &&
    !graphPlanarDecision (level13.getD 1218 dflt)) = true := by
  decide +kernel

theorem props13_1219 : (graphEndpointDecision (level13.getD 1219 dflt) && connCheck (level13.getD 1219 dflt) &&
    !graphPlanarDecision (level13.getD 1219 dflt)) = true := by
  decide +kernel

theorem props13_chunk121 : ∀ i ∈ List.range' 1210 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 1210 ∨ i = 1211 ∨ i = 1212 ∨ i = 1213 ∨ i = 1214 ∨ i = 1215 ∨ i = 1216 ∨ i = 1217 ∨ i = 1218 ∨ i = 1219 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_1210, props13_1211, props13_1212, props13_1213, props13_1214, props13_1215, props13_1216, props13_1217, props13_1218, props13_1219]

end SymPlGH.Paper.Census
