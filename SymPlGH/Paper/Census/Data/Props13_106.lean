module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_1060 : (graphEndpointDecision (level13.getD 1060 dflt) && connCheck (level13.getD 1060 dflt) &&
    !graphPlanarDecision (level13.getD 1060 dflt)) = true := by
  decide +kernel

theorem props13_1061 : (graphEndpointDecision (level13.getD 1061 dflt) && connCheck (level13.getD 1061 dflt) &&
    !graphPlanarDecision (level13.getD 1061 dflt)) = true := by
  decide +kernel

theorem props13_1062 : (graphEndpointDecision (level13.getD 1062 dflt) && connCheck (level13.getD 1062 dflt) &&
    !graphPlanarDecision (level13.getD 1062 dflt)) = true := by
  decide +kernel

theorem props13_1063 : (graphEndpointDecision (level13.getD 1063 dflt) && connCheck (level13.getD 1063 dflt) &&
    !graphPlanarDecision (level13.getD 1063 dflt)) = true := by
  decide +kernel

theorem props13_1064 : (graphEndpointDecision (level13.getD 1064 dflt) && connCheck (level13.getD 1064 dflt) &&
    !graphPlanarDecision (level13.getD 1064 dflt)) = true := by
  decide +kernel

theorem props13_1065 : (graphEndpointDecision (level13.getD 1065 dflt) && connCheck (level13.getD 1065 dflt) &&
    !graphPlanarDecision (level13.getD 1065 dflt)) = true := by
  decide +kernel

theorem props13_1066 : (graphEndpointDecision (level13.getD 1066 dflt) && connCheck (level13.getD 1066 dflt) &&
    !graphPlanarDecision (level13.getD 1066 dflt)) = true := by
  decide +kernel

theorem props13_1067 : (graphEndpointDecision (level13.getD 1067 dflt) && connCheck (level13.getD 1067 dflt) &&
    !graphPlanarDecision (level13.getD 1067 dflt)) = true := by
  decide +kernel

theorem props13_1068 : (graphEndpointDecision (level13.getD 1068 dflt) && connCheck (level13.getD 1068 dflt) &&
    !graphPlanarDecision (level13.getD 1068 dflt)) = true := by
  decide +kernel

theorem props13_1069 : (graphEndpointDecision (level13.getD 1069 dflt) && connCheck (level13.getD 1069 dflt) &&
    !graphPlanarDecision (level13.getD 1069 dflt)) = true := by
  decide +kernel

theorem props13_chunk106 : ∀ i ∈ List.range' 1060 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 1060 ∨ i = 1061 ∨ i = 1062 ∨ i = 1063 ∨ i = 1064 ∨ i = 1065 ∨ i = 1066 ∨ i = 1067 ∨ i = 1068 ∨ i = 1069 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_1060, props13_1061, props13_1062, props13_1063, props13_1064, props13_1065, props13_1066, props13_1067, props13_1068, props13_1069]

end SymPlGH.Paper.Census
