module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_1080 : (graphEndpointDecision (level13.getD 1080 dflt) && connCheck (level13.getD 1080 dflt) &&
    !graphPlanarDecision (level13.getD 1080 dflt)) = true := by
  decide +kernel

theorem props13_1081 : (graphEndpointDecision (level13.getD 1081 dflt) && connCheck (level13.getD 1081 dflt) &&
    !graphPlanarDecision (level13.getD 1081 dflt)) = true := by
  decide +kernel

theorem props13_1082 : (graphEndpointDecision (level13.getD 1082 dflt) && connCheck (level13.getD 1082 dflt) &&
    !graphPlanarDecision (level13.getD 1082 dflt)) = true := by
  decide +kernel

theorem props13_1083 : (graphEndpointDecision (level13.getD 1083 dflt) && connCheck (level13.getD 1083 dflt) &&
    !graphPlanarDecision (level13.getD 1083 dflt)) = true := by
  decide +kernel

theorem props13_1084 : (graphEndpointDecision (level13.getD 1084 dflt) && connCheck (level13.getD 1084 dflt) &&
    !graphPlanarDecision (level13.getD 1084 dflt)) = true := by
  decide +kernel

theorem props13_1085 : (graphEndpointDecision (level13.getD 1085 dflt) && connCheck (level13.getD 1085 dflt) &&
    !graphPlanarDecision (level13.getD 1085 dflt)) = true := by
  decide +kernel

theorem props13_1086 : (graphEndpointDecision (level13.getD 1086 dflt) && connCheck (level13.getD 1086 dflt) &&
    !graphPlanarDecision (level13.getD 1086 dflt)) = true := by
  decide +kernel

theorem props13_1087 : (graphEndpointDecision (level13.getD 1087 dflt) && connCheck (level13.getD 1087 dflt) &&
    !graphPlanarDecision (level13.getD 1087 dflt)) = true := by
  decide +kernel

theorem props13_1088 : (graphEndpointDecision (level13.getD 1088 dflt) && connCheck (level13.getD 1088 dflt) &&
    !graphPlanarDecision (level13.getD 1088 dflt)) = true := by
  decide +kernel

theorem props13_1089 : (graphEndpointDecision (level13.getD 1089 dflt) && connCheck (level13.getD 1089 dflt) &&
    !graphPlanarDecision (level13.getD 1089 dflt)) = true := by
  decide +kernel

theorem props13_chunk108 : ∀ i ∈ List.range' 1080 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 1080 ∨ i = 1081 ∨ i = 1082 ∨ i = 1083 ∨ i = 1084 ∨ i = 1085 ∨ i = 1086 ∨ i = 1087 ∨ i = 1088 ∨ i = 1089 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_1080, props13_1081, props13_1082, props13_1083, props13_1084, props13_1085, props13_1086, props13_1087, props13_1088, props13_1089]

end SymPlGH.Paper.Census
