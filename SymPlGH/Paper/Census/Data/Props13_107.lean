module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_1070 : (graphEndpointDecision (level13.getD 1070 dflt) && connCheck (level13.getD 1070 dflt) &&
    !graphPlanarDecision (level13.getD 1070 dflt)) = true := by
  decide +kernel

theorem props13_1071 : (graphEndpointDecision (level13.getD 1071 dflt) && connCheck (level13.getD 1071 dflt) &&
    !graphPlanarDecision (level13.getD 1071 dflt)) = true := by
  decide +kernel

theorem props13_1072 : (graphEndpointDecision (level13.getD 1072 dflt) && connCheck (level13.getD 1072 dflt) &&
    !graphPlanarDecision (level13.getD 1072 dflt)) = true := by
  decide +kernel

theorem props13_1073 : (graphEndpointDecision (level13.getD 1073 dflt) && connCheck (level13.getD 1073 dflt) &&
    !graphPlanarDecision (level13.getD 1073 dflt)) = true := by
  decide +kernel

theorem props13_1074 : (graphEndpointDecision (level13.getD 1074 dflt) && connCheck (level13.getD 1074 dflt) &&
    !graphPlanarDecision (level13.getD 1074 dflt)) = true := by
  decide +kernel

theorem props13_1075 : (graphEndpointDecision (level13.getD 1075 dflt) && connCheck (level13.getD 1075 dflt) &&
    !graphPlanarDecision (level13.getD 1075 dflt)) = true := by
  decide +kernel

theorem props13_1076 : (graphEndpointDecision (level13.getD 1076 dflt) && connCheck (level13.getD 1076 dflt) &&
    !graphPlanarDecision (level13.getD 1076 dflt)) = true := by
  decide +kernel

theorem props13_1077 : (graphEndpointDecision (level13.getD 1077 dflt) && connCheck (level13.getD 1077 dflt) &&
    !graphPlanarDecision (level13.getD 1077 dflt)) = true := by
  decide +kernel

theorem props13_1078 : (graphEndpointDecision (level13.getD 1078 dflt) && connCheck (level13.getD 1078 dflt) &&
    !graphPlanarDecision (level13.getD 1078 dflt)) = true := by
  decide +kernel

theorem props13_1079 : (graphEndpointDecision (level13.getD 1079 dflt) && connCheck (level13.getD 1079 dflt) &&
    !graphPlanarDecision (level13.getD 1079 dflt)) = true := by
  decide +kernel

theorem props13_chunk107 : ∀ i ∈ List.range' 1070 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 1070 ∨ i = 1071 ∨ i = 1072 ∨ i = 1073 ∨ i = 1074 ∨ i = 1075 ∨ i = 1076 ∨ i = 1077 ∨ i = 1078 ∨ i = 1079 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_1070, props13_1071, props13_1072, props13_1073, props13_1074, props13_1075, props13_1076, props13_1077, props13_1078, props13_1079]

end SymPlGH.Paper.Census
