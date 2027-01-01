module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_1180 : (graphEndpointDecision (level13.getD 1180 dflt) && connCheck (level13.getD 1180 dflt) &&
    !graphPlanarDecision (level13.getD 1180 dflt)) = true := by
  decide +kernel

theorem props13_1181 : (graphEndpointDecision (level13.getD 1181 dflt) && connCheck (level13.getD 1181 dflt) &&
    !graphPlanarDecision (level13.getD 1181 dflt)) = true := by
  decide +kernel

theorem props13_1182 : (graphEndpointDecision (level13.getD 1182 dflt) && connCheck (level13.getD 1182 dflt) &&
    !graphPlanarDecision (level13.getD 1182 dflt)) = true := by
  decide +kernel

theorem props13_1183 : (graphEndpointDecision (level13.getD 1183 dflt) && connCheck (level13.getD 1183 dflt) &&
    !graphPlanarDecision (level13.getD 1183 dflt)) = true := by
  decide +kernel

theorem props13_1184 : (graphEndpointDecision (level13.getD 1184 dflt) && connCheck (level13.getD 1184 dflt) &&
    !graphPlanarDecision (level13.getD 1184 dflt)) = true := by
  decide +kernel

theorem props13_1185 : (graphEndpointDecision (level13.getD 1185 dflt) && connCheck (level13.getD 1185 dflt) &&
    !graphPlanarDecision (level13.getD 1185 dflt)) = true := by
  decide +kernel

theorem props13_1186 : (graphEndpointDecision (level13.getD 1186 dflt) && connCheck (level13.getD 1186 dflt) &&
    !graphPlanarDecision (level13.getD 1186 dflt)) = true := by
  decide +kernel

theorem props13_1187 : (graphEndpointDecision (level13.getD 1187 dflt) && connCheck (level13.getD 1187 dflt) &&
    !graphPlanarDecision (level13.getD 1187 dflt)) = true := by
  decide +kernel

theorem props13_1188 : (graphEndpointDecision (level13.getD 1188 dflt) && connCheck (level13.getD 1188 dflt) &&
    !graphPlanarDecision (level13.getD 1188 dflt)) = true := by
  decide +kernel

theorem props13_1189 : (graphEndpointDecision (level13.getD 1189 dflt) && connCheck (level13.getD 1189 dflt) &&
    !graphPlanarDecision (level13.getD 1189 dflt)) = true := by
  decide +kernel

theorem props13_chunk118 : ∀ i ∈ List.range' 1180 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 1180 ∨ i = 1181 ∨ i = 1182 ∨ i = 1183 ∨ i = 1184 ∨ i = 1185 ∨ i = 1186 ∨ i = 1187 ∨ i = 1188 ∨ i = 1189 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_1180, props13_1181, props13_1182, props13_1183, props13_1184, props13_1185, props13_1186, props13_1187, props13_1188, props13_1189]

end SymPlGH.Paper.Census
