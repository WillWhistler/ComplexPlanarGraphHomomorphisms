module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_1310 : (graphEndpointDecision (level13.getD 1310 dflt) && connCheck (level13.getD 1310 dflt) &&
    !graphPlanarDecision (level13.getD 1310 dflt)) = true := by
  decide +kernel

theorem props13_1311 : (graphEndpointDecision (level13.getD 1311 dflt) && connCheck (level13.getD 1311 dflt) &&
    !graphPlanarDecision (level13.getD 1311 dflt)) = true := by
  decide +kernel

theorem props13_1312 : (graphEndpointDecision (level13.getD 1312 dflt) && connCheck (level13.getD 1312 dflt) &&
    !graphPlanarDecision (level13.getD 1312 dflt)) = true := by
  decide +kernel

theorem props13_1313 : (graphEndpointDecision (level13.getD 1313 dflt) && connCheck (level13.getD 1313 dflt) &&
    !graphPlanarDecision (level13.getD 1313 dflt)) = true := by
  decide +kernel

theorem props13_1314 : (graphEndpointDecision (level13.getD 1314 dflt) && connCheck (level13.getD 1314 dflt) &&
    !graphPlanarDecision (level13.getD 1314 dflt)) = true := by
  decide +kernel

theorem props13_1315 : (graphEndpointDecision (level13.getD 1315 dflt) && connCheck (level13.getD 1315 dflt) &&
    !graphPlanarDecision (level13.getD 1315 dflt)) = true := by
  decide +kernel

theorem props13_1316 : (graphEndpointDecision (level13.getD 1316 dflt) && connCheck (level13.getD 1316 dflt) &&
    !graphPlanarDecision (level13.getD 1316 dflt)) = true := by
  decide +kernel

theorem props13_1317 : (graphEndpointDecision (level13.getD 1317 dflt) && connCheck (level13.getD 1317 dflt) &&
    !graphPlanarDecision (level13.getD 1317 dflt)) = true := by
  decide +kernel

theorem props13_1318 : (graphEndpointDecision (level13.getD 1318 dflt) && connCheck (level13.getD 1318 dflt) &&
    !graphPlanarDecision (level13.getD 1318 dflt)) = true := by
  decide +kernel

theorem props13_1319 : (graphEndpointDecision (level13.getD 1319 dflt) && connCheck (level13.getD 1319 dflt) &&
    !graphPlanarDecision (level13.getD 1319 dflt)) = true := by
  decide +kernel

theorem props13_chunk131 : ∀ i ∈ List.range' 1310 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 1310 ∨ i = 1311 ∨ i = 1312 ∨ i = 1313 ∨ i = 1314 ∨ i = 1315 ∨ i = 1316 ∨ i = 1317 ∨ i = 1318 ∨ i = 1319 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_1310, props13_1311, props13_1312, props13_1313, props13_1314, props13_1315, props13_1316, props13_1317, props13_1318, props13_1319]

end SymPlGH.Paper.Census
