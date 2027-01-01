module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_1220 : (graphEndpointDecision (level13.getD 1220 dflt) && connCheck (level13.getD 1220 dflt) &&
    !graphPlanarDecision (level13.getD 1220 dflt)) = true := by
  decide +kernel

theorem props13_1221 : (graphEndpointDecision (level13.getD 1221 dflt) && connCheck (level13.getD 1221 dflt) &&
    !graphPlanarDecision (level13.getD 1221 dflt)) = true := by
  decide +kernel

theorem props13_1222 : (graphEndpointDecision (level13.getD 1222 dflt) && connCheck (level13.getD 1222 dflt) &&
    !graphPlanarDecision (level13.getD 1222 dflt)) = true := by
  decide +kernel

theorem props13_1223 : (graphEndpointDecision (level13.getD 1223 dflt) && connCheck (level13.getD 1223 dflt) &&
    !graphPlanarDecision (level13.getD 1223 dflt)) = true := by
  decide +kernel

theorem props13_1224 : (graphEndpointDecision (level13.getD 1224 dflt) && connCheck (level13.getD 1224 dflt) &&
    !graphPlanarDecision (level13.getD 1224 dflt)) = true := by
  decide +kernel

theorem props13_1225 : (graphEndpointDecision (level13.getD 1225 dflt) && connCheck (level13.getD 1225 dflt) &&
    !graphPlanarDecision (level13.getD 1225 dflt)) = true := by
  decide +kernel

theorem props13_1226 : (graphEndpointDecision (level13.getD 1226 dflt) && connCheck (level13.getD 1226 dflt) &&
    !graphPlanarDecision (level13.getD 1226 dflt)) = true := by
  decide +kernel

theorem props13_1227 : (graphEndpointDecision (level13.getD 1227 dflt) && connCheck (level13.getD 1227 dflt) &&
    !graphPlanarDecision (level13.getD 1227 dflt)) = true := by
  decide +kernel

theorem props13_1228 : (graphEndpointDecision (level13.getD 1228 dflt) && connCheck (level13.getD 1228 dflt) &&
    !graphPlanarDecision (level13.getD 1228 dflt)) = true := by
  decide +kernel

theorem props13_1229 : (graphEndpointDecision (level13.getD 1229 dflt) && connCheck (level13.getD 1229 dflt) &&
    !graphPlanarDecision (level13.getD 1229 dflt)) = true := by
  decide +kernel

theorem props13_chunk122 : ∀ i ∈ List.range' 1220 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 1220 ∨ i = 1221 ∨ i = 1222 ∨ i = 1223 ∨ i = 1224 ∨ i = 1225 ∨ i = 1226 ∨ i = 1227 ∨ i = 1228 ∨ i = 1229 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_1220, props13_1221, props13_1222, props13_1223, props13_1224, props13_1225, props13_1226, props13_1227, props13_1228, props13_1229]

end SymPlGH.Paper.Census
