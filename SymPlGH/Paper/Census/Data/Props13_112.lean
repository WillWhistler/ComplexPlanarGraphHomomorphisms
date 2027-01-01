module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_1120 : (graphEndpointDecision (level13.getD 1120 dflt) && connCheck (level13.getD 1120 dflt) &&
    !graphPlanarDecision (level13.getD 1120 dflt)) = true := by
  decide +kernel

theorem props13_1121 : (graphEndpointDecision (level13.getD 1121 dflt) && connCheck (level13.getD 1121 dflt) &&
    !graphPlanarDecision (level13.getD 1121 dflt)) = true := by
  decide +kernel

theorem props13_1122 : (graphEndpointDecision (level13.getD 1122 dflt) && connCheck (level13.getD 1122 dflt) &&
    !graphPlanarDecision (level13.getD 1122 dflt)) = true := by
  decide +kernel

theorem props13_1123 : (graphEndpointDecision (level13.getD 1123 dflt) && connCheck (level13.getD 1123 dflt) &&
    !graphPlanarDecision (level13.getD 1123 dflt)) = true := by
  decide +kernel

theorem props13_1124 : (graphEndpointDecision (level13.getD 1124 dflt) && connCheck (level13.getD 1124 dflt) &&
    !graphPlanarDecision (level13.getD 1124 dflt)) = true := by
  decide +kernel

theorem props13_1125 : (graphEndpointDecision (level13.getD 1125 dflt) && connCheck (level13.getD 1125 dflt) &&
    !graphPlanarDecision (level13.getD 1125 dflt)) = true := by
  decide +kernel

theorem props13_1126 : (graphEndpointDecision (level13.getD 1126 dflt) && connCheck (level13.getD 1126 dflt) &&
    !graphPlanarDecision (level13.getD 1126 dflt)) = true := by
  decide +kernel

theorem props13_1127 : (graphEndpointDecision (level13.getD 1127 dflt) && connCheck (level13.getD 1127 dflt) &&
    !graphPlanarDecision (level13.getD 1127 dflt)) = true := by
  decide +kernel

theorem props13_1128 : (graphEndpointDecision (level13.getD 1128 dflt) && connCheck (level13.getD 1128 dflt) &&
    !graphPlanarDecision (level13.getD 1128 dflt)) = true := by
  decide +kernel

theorem props13_1129 : (graphEndpointDecision (level13.getD 1129 dflt) && connCheck (level13.getD 1129 dflt) &&
    !graphPlanarDecision (level13.getD 1129 dflt)) = true := by
  decide +kernel

theorem props13_chunk112 : ∀ i ∈ List.range' 1120 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 1120 ∨ i = 1121 ∨ i = 1122 ∨ i = 1123 ∨ i = 1124 ∨ i = 1125 ∨ i = 1126 ∨ i = 1127 ∨ i = 1128 ∨ i = 1129 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_1120, props13_1121, props13_1122, props13_1123, props13_1124, props13_1125, props13_1126, props13_1127, props13_1128, props13_1129]

end SymPlGH.Paper.Census
