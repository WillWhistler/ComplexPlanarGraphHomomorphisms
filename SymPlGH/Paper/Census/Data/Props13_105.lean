module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_1050 : (graphEndpointDecision (level13.getD 1050 dflt) && connCheck (level13.getD 1050 dflt) &&
    !graphPlanarDecision (level13.getD 1050 dflt)) = true := by
  decide +kernel

theorem props13_1051 : (graphEndpointDecision (level13.getD 1051 dflt) && connCheck (level13.getD 1051 dflt) &&
    !graphPlanarDecision (level13.getD 1051 dflt)) = true := by
  decide +kernel

theorem props13_1052 : (graphEndpointDecision (level13.getD 1052 dflt) && connCheck (level13.getD 1052 dflt) &&
    !graphPlanarDecision (level13.getD 1052 dflt)) = true := by
  decide +kernel

theorem props13_1053 : (graphEndpointDecision (level13.getD 1053 dflt) && connCheck (level13.getD 1053 dflt) &&
    !graphPlanarDecision (level13.getD 1053 dflt)) = true := by
  decide +kernel

theorem props13_1054 : (graphEndpointDecision (level13.getD 1054 dflt) && connCheck (level13.getD 1054 dflt) &&
    !graphPlanarDecision (level13.getD 1054 dflt)) = true := by
  decide +kernel

theorem props13_1055 : (graphEndpointDecision (level13.getD 1055 dflt) && connCheck (level13.getD 1055 dflt) &&
    !graphPlanarDecision (level13.getD 1055 dflt)) = true := by
  decide +kernel

theorem props13_1056 : (graphEndpointDecision (level13.getD 1056 dflt) && connCheck (level13.getD 1056 dflt) &&
    !graphPlanarDecision (level13.getD 1056 dflt)) = true := by
  decide +kernel

theorem props13_1057 : (graphEndpointDecision (level13.getD 1057 dflt) && connCheck (level13.getD 1057 dflt) &&
    !graphPlanarDecision (level13.getD 1057 dflt)) = true := by
  decide +kernel

theorem props13_1058 : (graphEndpointDecision (level13.getD 1058 dflt) && connCheck (level13.getD 1058 dflt) &&
    !graphPlanarDecision (level13.getD 1058 dflt)) = true := by
  decide +kernel

theorem props13_1059 : (graphEndpointDecision (level13.getD 1059 dflt) && connCheck (level13.getD 1059 dflt) &&
    !graphPlanarDecision (level13.getD 1059 dflt)) = true := by
  decide +kernel

theorem props13_chunk105 : ∀ i ∈ List.range' 1050 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 1050 ∨ i = 1051 ∨ i = 1052 ∨ i = 1053 ∨ i = 1054 ∨ i = 1055 ∨ i = 1056 ∨ i = 1057 ∨ i = 1058 ∨ i = 1059 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_1050, props13_1051, props13_1052, props13_1053, props13_1054, props13_1055, props13_1056, props13_1057, props13_1058, props13_1059]

end SymPlGH.Paper.Census
