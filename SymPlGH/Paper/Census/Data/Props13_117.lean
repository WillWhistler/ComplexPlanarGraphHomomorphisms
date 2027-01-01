module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_1170 : (graphEndpointDecision (level13.getD 1170 dflt) && connCheck (level13.getD 1170 dflt) &&
    !graphPlanarDecision (level13.getD 1170 dflt)) = true := by
  decide +kernel

theorem props13_1171 : (graphEndpointDecision (level13.getD 1171 dflt) && connCheck (level13.getD 1171 dflt) &&
    !graphPlanarDecision (level13.getD 1171 dflt)) = true := by
  decide +kernel

theorem props13_1172 : (graphEndpointDecision (level13.getD 1172 dflt) && connCheck (level13.getD 1172 dflt) &&
    !graphPlanarDecision (level13.getD 1172 dflt)) = true := by
  decide +kernel

theorem props13_1173 : (graphEndpointDecision (level13.getD 1173 dflt) && connCheck (level13.getD 1173 dflt) &&
    !graphPlanarDecision (level13.getD 1173 dflt)) = true := by
  decide +kernel

theorem props13_1174 : (graphEndpointDecision (level13.getD 1174 dflt) && connCheck (level13.getD 1174 dflt) &&
    !graphPlanarDecision (level13.getD 1174 dflt)) = true := by
  decide +kernel

theorem props13_1175 : (graphEndpointDecision (level13.getD 1175 dflt) && connCheck (level13.getD 1175 dflt) &&
    !graphPlanarDecision (level13.getD 1175 dflt)) = true := by
  decide +kernel

theorem props13_1176 : (graphEndpointDecision (level13.getD 1176 dflt) && connCheck (level13.getD 1176 dflt) &&
    !graphPlanarDecision (level13.getD 1176 dflt)) = true := by
  decide +kernel

theorem props13_1177 : (graphEndpointDecision (level13.getD 1177 dflt) && connCheck (level13.getD 1177 dflt) &&
    !graphPlanarDecision (level13.getD 1177 dflt)) = true := by
  decide +kernel

theorem props13_1178 : (graphEndpointDecision (level13.getD 1178 dflt) && connCheck (level13.getD 1178 dflt) &&
    !graphPlanarDecision (level13.getD 1178 dflt)) = true := by
  decide +kernel

theorem props13_1179 : (graphEndpointDecision (level13.getD 1179 dflt) && connCheck (level13.getD 1179 dflt) &&
    !graphPlanarDecision (level13.getD 1179 dflt)) = true := by
  decide +kernel

theorem props13_chunk117 : ∀ i ∈ List.range' 1170 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 1170 ∨ i = 1171 ∨ i = 1172 ∨ i = 1173 ∨ i = 1174 ∨ i = 1175 ∨ i = 1176 ∨ i = 1177 ∨ i = 1178 ∨ i = 1179 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_1170, props13_1171, props13_1172, props13_1173, props13_1174, props13_1175, props13_1176, props13_1177, props13_1178, props13_1179]

end SymPlGH.Paper.Census
