module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_1200 : (graphEndpointDecision (level13.getD 1200 dflt) && connCheck (level13.getD 1200 dflt) &&
    !graphPlanarDecision (level13.getD 1200 dflt)) = true := by
  decide +kernel

theorem props13_1201 : (graphEndpointDecision (level13.getD 1201 dflt) && connCheck (level13.getD 1201 dflt) &&
    !graphPlanarDecision (level13.getD 1201 dflt)) = true := by
  decide +kernel

theorem props13_1202 : (graphEndpointDecision (level13.getD 1202 dflt) && connCheck (level13.getD 1202 dflt) &&
    !graphPlanarDecision (level13.getD 1202 dflt)) = true := by
  decide +kernel

theorem props13_1203 : (graphEndpointDecision (level13.getD 1203 dflt) && connCheck (level13.getD 1203 dflt) &&
    !graphPlanarDecision (level13.getD 1203 dflt)) = true := by
  decide +kernel

theorem props13_1204 : (graphEndpointDecision (level13.getD 1204 dflt) && connCheck (level13.getD 1204 dflt) &&
    !graphPlanarDecision (level13.getD 1204 dflt)) = true := by
  decide +kernel

theorem props13_1205 : (graphEndpointDecision (level13.getD 1205 dflt) && connCheck (level13.getD 1205 dflt) &&
    !graphPlanarDecision (level13.getD 1205 dflt)) = true := by
  decide +kernel

theorem props13_1206 : (graphEndpointDecision (level13.getD 1206 dflt) && connCheck (level13.getD 1206 dflt) &&
    !graphPlanarDecision (level13.getD 1206 dflt)) = true := by
  decide +kernel

theorem props13_1207 : (graphEndpointDecision (level13.getD 1207 dflt) && connCheck (level13.getD 1207 dflt) &&
    !graphPlanarDecision (level13.getD 1207 dflt)) = true := by
  decide +kernel

theorem props13_1208 : (graphEndpointDecision (level13.getD 1208 dflt) && connCheck (level13.getD 1208 dflt) &&
    !graphPlanarDecision (level13.getD 1208 dflt)) = true := by
  decide +kernel

theorem props13_1209 : (graphEndpointDecision (level13.getD 1209 dflt) && connCheck (level13.getD 1209 dflt) &&
    !graphPlanarDecision (level13.getD 1209 dflt)) = true := by
  decide +kernel

theorem props13_chunk120 : ∀ i ∈ List.range' 1200 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 1200 ∨ i = 1201 ∨ i = 1202 ∨ i = 1203 ∨ i = 1204 ∨ i = 1205 ∨ i = 1206 ∨ i = 1207 ∨ i = 1208 ∨ i = 1209 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_1200, props13_1201, props13_1202, props13_1203, props13_1204, props13_1205, props13_1206, props13_1207, props13_1208, props13_1209]

end SymPlGH.Paper.Census
