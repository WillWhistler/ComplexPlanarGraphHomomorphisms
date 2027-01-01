module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_1260 : (graphEndpointDecision (level13.getD 1260 dflt) && connCheck (level13.getD 1260 dflt) &&
    !graphPlanarDecision (level13.getD 1260 dflt)) = true := by
  decide +kernel

theorem props13_1261 : (graphEndpointDecision (level13.getD 1261 dflt) && connCheck (level13.getD 1261 dflt) &&
    !graphPlanarDecision (level13.getD 1261 dflt)) = true := by
  decide +kernel

theorem props13_1262 : (graphEndpointDecision (level13.getD 1262 dflt) && connCheck (level13.getD 1262 dflt) &&
    !graphPlanarDecision (level13.getD 1262 dflt)) = true := by
  decide +kernel

theorem props13_1263 : (graphEndpointDecision (level13.getD 1263 dflt) && connCheck (level13.getD 1263 dflt) &&
    !graphPlanarDecision (level13.getD 1263 dflt)) = true := by
  decide +kernel

theorem props13_1264 : (graphEndpointDecision (level13.getD 1264 dflt) && connCheck (level13.getD 1264 dflt) &&
    !graphPlanarDecision (level13.getD 1264 dflt)) = true := by
  decide +kernel

theorem props13_1265 : (graphEndpointDecision (level13.getD 1265 dflt) && connCheck (level13.getD 1265 dflt) &&
    !graphPlanarDecision (level13.getD 1265 dflt)) = true := by
  decide +kernel

theorem props13_1266 : (graphEndpointDecision (level13.getD 1266 dflt) && connCheck (level13.getD 1266 dflt) &&
    !graphPlanarDecision (level13.getD 1266 dflt)) = true := by
  decide +kernel

theorem props13_1267 : (graphEndpointDecision (level13.getD 1267 dflt) && connCheck (level13.getD 1267 dflt) &&
    !graphPlanarDecision (level13.getD 1267 dflt)) = true := by
  decide +kernel

theorem props13_1268 : (graphEndpointDecision (level13.getD 1268 dflt) && connCheck (level13.getD 1268 dflt) &&
    !graphPlanarDecision (level13.getD 1268 dflt)) = true := by
  decide +kernel

theorem props13_1269 : (graphEndpointDecision (level13.getD 1269 dflt) && connCheck (level13.getD 1269 dflt) &&
    !graphPlanarDecision (level13.getD 1269 dflt)) = true := by
  decide +kernel

theorem props13_chunk126 : ∀ i ∈ List.range' 1260 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 1260 ∨ i = 1261 ∨ i = 1262 ∨ i = 1263 ∨ i = 1264 ∨ i = 1265 ∨ i = 1266 ∨ i = 1267 ∨ i = 1268 ∨ i = 1269 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_1260, props13_1261, props13_1262, props13_1263, props13_1264, props13_1265, props13_1266, props13_1267, props13_1268, props13_1269]

end SymPlGH.Paper.Census
