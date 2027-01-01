module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_1090 : (graphEndpointDecision (level13.getD 1090 dflt) && connCheck (level13.getD 1090 dflt) &&
    !graphPlanarDecision (level13.getD 1090 dflt)) = true := by
  decide +kernel

theorem props13_1091 : (graphEndpointDecision (level13.getD 1091 dflt) && connCheck (level13.getD 1091 dflt) &&
    !graphPlanarDecision (level13.getD 1091 dflt)) = true := by
  decide +kernel

theorem props13_1092 : (graphEndpointDecision (level13.getD 1092 dflt) && connCheck (level13.getD 1092 dflt) &&
    !graphPlanarDecision (level13.getD 1092 dflt)) = true := by
  decide +kernel

theorem props13_1093 : (graphEndpointDecision (level13.getD 1093 dflt) && connCheck (level13.getD 1093 dflt) &&
    !graphPlanarDecision (level13.getD 1093 dflt)) = true := by
  decide +kernel

theorem props13_1094 : (graphEndpointDecision (level13.getD 1094 dflt) && connCheck (level13.getD 1094 dflt) &&
    !graphPlanarDecision (level13.getD 1094 dflt)) = true := by
  decide +kernel

theorem props13_1095 : (graphEndpointDecision (level13.getD 1095 dflt) && connCheck (level13.getD 1095 dflt) &&
    !graphPlanarDecision (level13.getD 1095 dflt)) = true := by
  decide +kernel

theorem props13_1096 : (graphEndpointDecision (level13.getD 1096 dflt) && connCheck (level13.getD 1096 dflt) &&
    !graphPlanarDecision (level13.getD 1096 dflt)) = true := by
  decide +kernel

theorem props13_1097 : (graphEndpointDecision (level13.getD 1097 dflt) && connCheck (level13.getD 1097 dflt) &&
    !graphPlanarDecision (level13.getD 1097 dflt)) = true := by
  decide +kernel

theorem props13_1098 : (graphEndpointDecision (level13.getD 1098 dflt) && connCheck (level13.getD 1098 dflt) &&
    !graphPlanarDecision (level13.getD 1098 dflt)) = true := by
  decide +kernel

theorem props13_1099 : (graphEndpointDecision (level13.getD 1099 dflt) && connCheck (level13.getD 1099 dflt) &&
    !graphPlanarDecision (level13.getD 1099 dflt)) = true := by
  decide +kernel

theorem props13_chunk109 : ∀ i ∈ List.range' 1090 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 1090 ∨ i = 1091 ∨ i = 1092 ∨ i = 1093 ∨ i = 1094 ∨ i = 1095 ∨ i = 1096 ∨ i = 1097 ∨ i = 1098 ∨ i = 1099 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_1090, props13_1091, props13_1092, props13_1093, props13_1094, props13_1095, props13_1096, props13_1097, props13_1098, props13_1099]

end SymPlGH.Paper.Census
