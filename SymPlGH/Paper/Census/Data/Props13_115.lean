module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_1150 : (graphEndpointDecision (level13.getD 1150 dflt) && connCheck (level13.getD 1150 dflt) &&
    !graphPlanarDecision (level13.getD 1150 dflt)) = true := by
  decide +kernel

theorem props13_1151 : (graphEndpointDecision (level13.getD 1151 dflt) && connCheck (level13.getD 1151 dflt) &&
    !graphPlanarDecision (level13.getD 1151 dflt)) = true := by
  decide +kernel

theorem props13_1152 : (graphEndpointDecision (level13.getD 1152 dflt) && connCheck (level13.getD 1152 dflt) &&
    !graphPlanarDecision (level13.getD 1152 dflt)) = true := by
  decide +kernel

theorem props13_1153 : (graphEndpointDecision (level13.getD 1153 dflt) && connCheck (level13.getD 1153 dflt) &&
    !graphPlanarDecision (level13.getD 1153 dflt)) = true := by
  decide +kernel

theorem props13_1154 : (graphEndpointDecision (level13.getD 1154 dflt) && connCheck (level13.getD 1154 dflt) &&
    !graphPlanarDecision (level13.getD 1154 dflt)) = true := by
  decide +kernel

theorem props13_1155 : (graphEndpointDecision (level13.getD 1155 dflt) && connCheck (level13.getD 1155 dflt) &&
    !graphPlanarDecision (level13.getD 1155 dflt)) = true := by
  decide +kernel

theorem props13_1156 : (graphEndpointDecision (level13.getD 1156 dflt) && connCheck (level13.getD 1156 dflt) &&
    !graphPlanarDecision (level13.getD 1156 dflt)) = true := by
  decide +kernel

theorem props13_1157 : (graphEndpointDecision (level13.getD 1157 dflt) && connCheck (level13.getD 1157 dflt) &&
    !graphPlanarDecision (level13.getD 1157 dflt)) = true := by
  decide +kernel

theorem props13_1158 : (graphEndpointDecision (level13.getD 1158 dflt) && connCheck (level13.getD 1158 dflt) &&
    !graphPlanarDecision (level13.getD 1158 dflt)) = true := by
  decide +kernel

theorem props13_1159 : (graphEndpointDecision (level13.getD 1159 dflt) && connCheck (level13.getD 1159 dflt) &&
    !graphPlanarDecision (level13.getD 1159 dflt)) = true := by
  decide +kernel

theorem props13_chunk115 : ∀ i ∈ List.range' 1150 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 1150 ∨ i = 1151 ∨ i = 1152 ∨ i = 1153 ∨ i = 1154 ∨ i = 1155 ∨ i = 1156 ∨ i = 1157 ∨ i = 1158 ∨ i = 1159 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_1150, props13_1151, props13_1152, props13_1153, props13_1154, props13_1155, props13_1156, props13_1157, props13_1158, props13_1159]

end SymPlGH.Paper.Census
