module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_1130 : (graphEndpointDecision (level13.getD 1130 dflt) && connCheck (level13.getD 1130 dflt) &&
    !graphPlanarDecision (level13.getD 1130 dflt)) = true := by
  decide +kernel

theorem props13_1131 : (graphEndpointDecision (level13.getD 1131 dflt) && connCheck (level13.getD 1131 dflt) &&
    !graphPlanarDecision (level13.getD 1131 dflt)) = true := by
  decide +kernel

theorem props13_1132 : (graphEndpointDecision (level13.getD 1132 dflt) && connCheck (level13.getD 1132 dflt) &&
    !graphPlanarDecision (level13.getD 1132 dflt)) = true := by
  decide +kernel

theorem props13_1133 : (graphEndpointDecision (level13.getD 1133 dflt) && connCheck (level13.getD 1133 dflt) &&
    !graphPlanarDecision (level13.getD 1133 dflt)) = true := by
  decide +kernel

theorem props13_1134 : (graphEndpointDecision (level13.getD 1134 dflt) && connCheck (level13.getD 1134 dflt) &&
    !graphPlanarDecision (level13.getD 1134 dflt)) = true := by
  decide +kernel

theorem props13_1135 : (graphEndpointDecision (level13.getD 1135 dflt) && connCheck (level13.getD 1135 dflt) &&
    !graphPlanarDecision (level13.getD 1135 dflt)) = true := by
  decide +kernel

theorem props13_1136 : (graphEndpointDecision (level13.getD 1136 dflt) && connCheck (level13.getD 1136 dflt) &&
    !graphPlanarDecision (level13.getD 1136 dflt)) = true := by
  decide +kernel

theorem props13_1137 : (graphEndpointDecision (level13.getD 1137 dflt) && connCheck (level13.getD 1137 dflt) &&
    !graphPlanarDecision (level13.getD 1137 dflt)) = true := by
  decide +kernel

theorem props13_1138 : (graphEndpointDecision (level13.getD 1138 dflt) && connCheck (level13.getD 1138 dflt) &&
    !graphPlanarDecision (level13.getD 1138 dflt)) = true := by
  decide +kernel

theorem props13_1139 : (graphEndpointDecision (level13.getD 1139 dflt) && connCheck (level13.getD 1139 dflt) &&
    !graphPlanarDecision (level13.getD 1139 dflt)) = true := by
  decide +kernel

theorem props13_chunk113 : ∀ i ∈ List.range' 1130 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 1130 ∨ i = 1131 ∨ i = 1132 ∨ i = 1133 ∨ i = 1134 ∨ i = 1135 ∨ i = 1136 ∨ i = 1137 ∨ i = 1138 ∨ i = 1139 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_1130, props13_1131, props13_1132, props13_1133, props13_1134, props13_1135, props13_1136, props13_1137, props13_1138, props13_1139]

end SymPlGH.Paper.Census
