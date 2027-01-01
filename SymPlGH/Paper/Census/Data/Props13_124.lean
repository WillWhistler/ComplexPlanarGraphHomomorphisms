module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_1240 : (graphEndpointDecision (level13.getD 1240 dflt) && connCheck (level13.getD 1240 dflt) &&
    !graphPlanarDecision (level13.getD 1240 dflt)) = true := by
  decide +kernel

theorem props13_1241 : (graphEndpointDecision (level13.getD 1241 dflt) && connCheck (level13.getD 1241 dflt) &&
    !graphPlanarDecision (level13.getD 1241 dflt)) = true := by
  decide +kernel

theorem props13_1242 : (graphEndpointDecision (level13.getD 1242 dflt) && connCheck (level13.getD 1242 dflt) &&
    !graphPlanarDecision (level13.getD 1242 dflt)) = true := by
  decide +kernel

theorem props13_1243 : (graphEndpointDecision (level13.getD 1243 dflt) && connCheck (level13.getD 1243 dflt) &&
    !graphPlanarDecision (level13.getD 1243 dflt)) = true := by
  decide +kernel

theorem props13_1244 : (graphEndpointDecision (level13.getD 1244 dflt) && connCheck (level13.getD 1244 dflt) &&
    !graphPlanarDecision (level13.getD 1244 dflt)) = true := by
  decide +kernel

theorem props13_1245 : (graphEndpointDecision (level13.getD 1245 dflt) && connCheck (level13.getD 1245 dflt) &&
    !graphPlanarDecision (level13.getD 1245 dflt)) = true := by
  decide +kernel

theorem props13_1246 : (graphEndpointDecision (level13.getD 1246 dflt) && connCheck (level13.getD 1246 dflt) &&
    !graphPlanarDecision (level13.getD 1246 dflt)) = true := by
  decide +kernel

theorem props13_1247 : (graphEndpointDecision (level13.getD 1247 dflt) && connCheck (level13.getD 1247 dflt) &&
    !graphPlanarDecision (level13.getD 1247 dflt)) = true := by
  decide +kernel

theorem props13_1248 : (graphEndpointDecision (level13.getD 1248 dflt) && connCheck (level13.getD 1248 dflt) &&
    !graphPlanarDecision (level13.getD 1248 dflt)) = true := by
  decide +kernel

theorem props13_1249 : (graphEndpointDecision (level13.getD 1249 dflt) && connCheck (level13.getD 1249 dflt) &&
    !graphPlanarDecision (level13.getD 1249 dflt)) = true := by
  decide +kernel

theorem props13_chunk124 : ∀ i ∈ List.range' 1240 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 1240 ∨ i = 1241 ∨ i = 1242 ∨ i = 1243 ∨ i = 1244 ∨ i = 1245 ∨ i = 1246 ∨ i = 1247 ∨ i = 1248 ∨ i = 1249 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_1240, props13_1241, props13_1242, props13_1243, props13_1244, props13_1245, props13_1246, props13_1247, props13_1248, props13_1249]

end SymPlGH.Paper.Census
