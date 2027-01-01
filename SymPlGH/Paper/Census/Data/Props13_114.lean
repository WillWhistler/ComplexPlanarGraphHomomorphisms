module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_1140 : (graphEndpointDecision (level13.getD 1140 dflt) && connCheck (level13.getD 1140 dflt) &&
    !graphPlanarDecision (level13.getD 1140 dflt)) = true := by
  decide +kernel

theorem props13_1141 : (graphEndpointDecision (level13.getD 1141 dflt) && connCheck (level13.getD 1141 dflt) &&
    !graphPlanarDecision (level13.getD 1141 dflt)) = true := by
  decide +kernel

theorem props13_1142 : (graphEndpointDecision (level13.getD 1142 dflt) && connCheck (level13.getD 1142 dflt) &&
    !graphPlanarDecision (level13.getD 1142 dflt)) = true := by
  decide +kernel

theorem props13_1143 : (graphEndpointDecision (level13.getD 1143 dflt) && connCheck (level13.getD 1143 dflt) &&
    !graphPlanarDecision (level13.getD 1143 dflt)) = true := by
  decide +kernel

theorem props13_1144 : (graphEndpointDecision (level13.getD 1144 dflt) && connCheck (level13.getD 1144 dflt) &&
    !graphPlanarDecision (level13.getD 1144 dflt)) = true := by
  decide +kernel

theorem props13_1145 : (graphEndpointDecision (level13.getD 1145 dflt) && connCheck (level13.getD 1145 dflt) &&
    !graphPlanarDecision (level13.getD 1145 dflt)) = true := by
  decide +kernel

theorem props13_1146 : (graphEndpointDecision (level13.getD 1146 dflt) && connCheck (level13.getD 1146 dflt) &&
    !graphPlanarDecision (level13.getD 1146 dflt)) = true := by
  decide +kernel

theorem props13_1147 : (graphEndpointDecision (level13.getD 1147 dflt) && connCheck (level13.getD 1147 dflt) &&
    !graphPlanarDecision (level13.getD 1147 dflt)) = true := by
  decide +kernel

theorem props13_1148 : (graphEndpointDecision (level13.getD 1148 dflt) && connCheck (level13.getD 1148 dflt) &&
    !graphPlanarDecision (level13.getD 1148 dflt)) = true := by
  decide +kernel

theorem props13_1149 : (graphEndpointDecision (level13.getD 1149 dflt) && connCheck (level13.getD 1149 dflt) &&
    !graphPlanarDecision (level13.getD 1149 dflt)) = true := by
  decide +kernel

theorem props13_chunk114 : ∀ i ∈ List.range' 1140 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 1140 ∨ i = 1141 ∨ i = 1142 ∨ i = 1143 ∨ i = 1144 ∨ i = 1145 ∨ i = 1146 ∨ i = 1147 ∨ i = 1148 ∨ i = 1149 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_1140, props13_1141, props13_1142, props13_1143, props13_1144, props13_1145, props13_1146, props13_1147, props13_1148, props13_1149]

end SymPlGH.Paper.Census
