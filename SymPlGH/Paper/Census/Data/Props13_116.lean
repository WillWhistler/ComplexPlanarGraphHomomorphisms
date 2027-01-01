module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_1160 : (graphEndpointDecision (level13.getD 1160 dflt) && connCheck (level13.getD 1160 dflt) &&
    !graphPlanarDecision (level13.getD 1160 dflt)) = true := by
  decide +kernel

theorem props13_1161 : (graphEndpointDecision (level13.getD 1161 dflt) && connCheck (level13.getD 1161 dflt) &&
    !graphPlanarDecision (level13.getD 1161 dflt)) = true := by
  decide +kernel

theorem props13_1162 : (graphEndpointDecision (level13.getD 1162 dflt) && connCheck (level13.getD 1162 dflt) &&
    !graphPlanarDecision (level13.getD 1162 dflt)) = true := by
  decide +kernel

theorem props13_1163 : (graphEndpointDecision (level13.getD 1163 dflt) && connCheck (level13.getD 1163 dflt) &&
    !graphPlanarDecision (level13.getD 1163 dflt)) = true := by
  decide +kernel

theorem props13_1164 : (graphEndpointDecision (level13.getD 1164 dflt) && connCheck (level13.getD 1164 dflt) &&
    !graphPlanarDecision (level13.getD 1164 dflt)) = true := by
  decide +kernel

theorem props13_1165 : (graphEndpointDecision (level13.getD 1165 dflt) && connCheck (level13.getD 1165 dflt) &&
    !graphPlanarDecision (level13.getD 1165 dflt)) = true := by
  decide +kernel

theorem props13_1166 : (graphEndpointDecision (level13.getD 1166 dflt) && connCheck (level13.getD 1166 dflt) &&
    !graphPlanarDecision (level13.getD 1166 dflt)) = true := by
  decide +kernel

theorem props13_1167 : (graphEndpointDecision (level13.getD 1167 dflt) && connCheck (level13.getD 1167 dflt) &&
    !graphPlanarDecision (level13.getD 1167 dflt)) = true := by
  decide +kernel

theorem props13_1168 : (graphEndpointDecision (level13.getD 1168 dflt) && connCheck (level13.getD 1168 dflt) &&
    !graphPlanarDecision (level13.getD 1168 dflt)) = true := by
  decide +kernel

theorem props13_1169 : (graphEndpointDecision (level13.getD 1169 dflt) && connCheck (level13.getD 1169 dflt) &&
    !graphPlanarDecision (level13.getD 1169 dflt)) = true := by
  decide +kernel

theorem props13_chunk116 : ∀ i ∈ List.range' 1160 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 1160 ∨ i = 1161 ∨ i = 1162 ∨ i = 1163 ∨ i = 1164 ∨ i = 1165 ∨ i = 1166 ∨ i = 1167 ∨ i = 1168 ∨ i = 1169 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_1160, props13_1161, props13_1162, props13_1163, props13_1164, props13_1165, props13_1166, props13_1167, props13_1168, props13_1169]

end SymPlGH.Paper.Census
