module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_3100 : (graphEndpointDecision (level13.getD 3100 dflt) && connCheck (level13.getD 3100 dflt) &&
    !graphPlanarDecision (level13.getD 3100 dflt)) = true := by
  decide +kernel

theorem props13_3101 : (graphEndpointDecision (level13.getD 3101 dflt) && connCheck (level13.getD 3101 dflt) &&
    !graphPlanarDecision (level13.getD 3101 dflt)) = true := by
  decide +kernel

theorem props13_3102 : (graphEndpointDecision (level13.getD 3102 dflt) && connCheck (level13.getD 3102 dflt) &&
    !graphPlanarDecision (level13.getD 3102 dflt)) = true := by
  decide +kernel

theorem props13_3103 : (graphEndpointDecision (level13.getD 3103 dflt) && connCheck (level13.getD 3103 dflt) &&
    !graphPlanarDecision (level13.getD 3103 dflt)) = true := by
  decide +kernel

theorem props13_3104 : (graphEndpointDecision (level13.getD 3104 dflt) && connCheck (level13.getD 3104 dflt) &&
    !graphPlanarDecision (level13.getD 3104 dflt)) = true := by
  decide +kernel

theorem props13_3105 : (graphEndpointDecision (level13.getD 3105 dflt) && connCheck (level13.getD 3105 dflt) &&
    !graphPlanarDecision (level13.getD 3105 dflt)) = true := by
  decide +kernel

theorem props13_3106 : (graphEndpointDecision (level13.getD 3106 dflt) && connCheck (level13.getD 3106 dflt) &&
    !graphPlanarDecision (level13.getD 3106 dflt)) = true := by
  decide +kernel

theorem props13_3107 : (graphEndpointDecision (level13.getD 3107 dflt) && connCheck (level13.getD 3107 dflt) &&
    !graphPlanarDecision (level13.getD 3107 dflt)) = true := by
  decide +kernel

theorem props13_3108 : (graphEndpointDecision (level13.getD 3108 dflt) && connCheck (level13.getD 3108 dflt) &&
    !graphPlanarDecision (level13.getD 3108 dflt)) = true := by
  decide +kernel

theorem props13_3109 : (graphEndpointDecision (level13.getD 3109 dflt) && connCheck (level13.getD 3109 dflt) &&
    !graphPlanarDecision (level13.getD 3109 dflt)) = true := by
  decide +kernel

theorem props13_chunk310 : ∀ i ∈ List.range' 3100 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 3100 ∨ i = 3101 ∨ i = 3102 ∨ i = 3103 ∨ i = 3104 ∨ i = 3105 ∨ i = 3106 ∨ i = 3107 ∨ i = 3108 ∨ i = 3109 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_3100, props13_3101, props13_3102, props13_3103, props13_3104, props13_3105, props13_3106, props13_3107, props13_3108, props13_3109]

end SymPlGH.Paper.Census
