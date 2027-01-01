module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_1100 : (graphEndpointDecision (level13.getD 1100 dflt) && connCheck (level13.getD 1100 dflt) &&
    !graphPlanarDecision (level13.getD 1100 dflt)) = true := by
  decide +kernel

theorem props13_1101 : (graphEndpointDecision (level13.getD 1101 dflt) && connCheck (level13.getD 1101 dflt) &&
    !graphPlanarDecision (level13.getD 1101 dflt)) = true := by
  decide +kernel

theorem props13_1102 : (graphEndpointDecision (level13.getD 1102 dflt) && connCheck (level13.getD 1102 dflt) &&
    !graphPlanarDecision (level13.getD 1102 dflt)) = true := by
  decide +kernel

theorem props13_1103 : (graphEndpointDecision (level13.getD 1103 dflt) && connCheck (level13.getD 1103 dflt) &&
    !graphPlanarDecision (level13.getD 1103 dflt)) = true := by
  decide +kernel

theorem props13_1104 : (graphEndpointDecision (level13.getD 1104 dflt) && connCheck (level13.getD 1104 dflt) &&
    !graphPlanarDecision (level13.getD 1104 dflt)) = true := by
  decide +kernel

theorem props13_1105 : (graphEndpointDecision (level13.getD 1105 dflt) && connCheck (level13.getD 1105 dflt) &&
    !graphPlanarDecision (level13.getD 1105 dflt)) = true := by
  decide +kernel

theorem props13_1106 : (graphEndpointDecision (level13.getD 1106 dflt) && connCheck (level13.getD 1106 dflt) &&
    !graphPlanarDecision (level13.getD 1106 dflt)) = true := by
  decide +kernel

theorem props13_1107 : (graphEndpointDecision (level13.getD 1107 dflt) && connCheck (level13.getD 1107 dflt) &&
    !graphPlanarDecision (level13.getD 1107 dflt)) = true := by
  decide +kernel

theorem props13_1108 : (graphEndpointDecision (level13.getD 1108 dflt) && connCheck (level13.getD 1108 dflt) &&
    !graphPlanarDecision (level13.getD 1108 dflt)) = true := by
  decide +kernel

theorem props13_1109 : (graphEndpointDecision (level13.getD 1109 dflt) && connCheck (level13.getD 1109 dflt) &&
    !graphPlanarDecision (level13.getD 1109 dflt)) = true := by
  decide +kernel

theorem props13_chunk110 : ∀ i ∈ List.range' 1100 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 1100 ∨ i = 1101 ∨ i = 1102 ∨ i = 1103 ∨ i = 1104 ∨ i = 1105 ∨ i = 1106 ∨ i = 1107 ∨ i = 1108 ∨ i = 1109 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_1100, props13_1101, props13_1102, props13_1103, props13_1104, props13_1105, props13_1106, props13_1107, props13_1108, props13_1109]

end SymPlGH.Paper.Census
