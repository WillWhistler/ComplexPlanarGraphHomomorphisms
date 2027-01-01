module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_1110 : (graphEndpointDecision (level13.getD 1110 dflt) && connCheck (level13.getD 1110 dflt) &&
    !graphPlanarDecision (level13.getD 1110 dflt)) = true := by
  decide +kernel

theorem props13_1111 : (graphEndpointDecision (level13.getD 1111 dflt) && connCheck (level13.getD 1111 dflt) &&
    !graphPlanarDecision (level13.getD 1111 dflt)) = true := by
  decide +kernel

theorem props13_1112 : (graphEndpointDecision (level13.getD 1112 dflt) && connCheck (level13.getD 1112 dflt) &&
    !graphPlanarDecision (level13.getD 1112 dflt)) = true := by
  decide +kernel

theorem props13_1113 : (graphEndpointDecision (level13.getD 1113 dflt) && connCheck (level13.getD 1113 dflt) &&
    !graphPlanarDecision (level13.getD 1113 dflt)) = true := by
  decide +kernel

theorem props13_1114 : (graphEndpointDecision (level13.getD 1114 dflt) && connCheck (level13.getD 1114 dflt) &&
    !graphPlanarDecision (level13.getD 1114 dflt)) = true := by
  decide +kernel

theorem props13_1115 : (graphEndpointDecision (level13.getD 1115 dflt) && connCheck (level13.getD 1115 dflt) &&
    !graphPlanarDecision (level13.getD 1115 dflt)) = true := by
  decide +kernel

theorem props13_1116 : (graphEndpointDecision (level13.getD 1116 dflt) && connCheck (level13.getD 1116 dflt) &&
    !graphPlanarDecision (level13.getD 1116 dflt)) = true := by
  decide +kernel

theorem props13_1117 : (graphEndpointDecision (level13.getD 1117 dflt) && connCheck (level13.getD 1117 dflt) &&
    !graphPlanarDecision (level13.getD 1117 dflt)) = true := by
  decide +kernel

theorem props13_1118 : (graphEndpointDecision (level13.getD 1118 dflt) && connCheck (level13.getD 1118 dflt) &&
    !graphPlanarDecision (level13.getD 1118 dflt)) = true := by
  decide +kernel

theorem props13_1119 : (graphEndpointDecision (level13.getD 1119 dflt) && connCheck (level13.getD 1119 dflt) &&
    !graphPlanarDecision (level13.getD 1119 dflt)) = true := by
  decide +kernel

theorem props13_chunk111 : ∀ i ∈ List.range' 1110 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 1110 ∨ i = 1111 ∨ i = 1112 ∨ i = 1113 ∨ i = 1114 ∨ i = 1115 ∨ i = 1116 ∨ i = 1117 ∨ i = 1118 ∨ i = 1119 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_1110, props13_1111, props13_1112, props13_1113, props13_1114, props13_1115, props13_1116, props13_1117, props13_1118, props13_1119]

end SymPlGH.Paper.Census
