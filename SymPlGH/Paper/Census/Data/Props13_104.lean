module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_1040 : (graphEndpointDecision (level13.getD 1040 dflt) && connCheck (level13.getD 1040 dflt) &&
    !graphPlanarDecision (level13.getD 1040 dflt)) = true := by
  decide +kernel

theorem props13_1041 : (graphEndpointDecision (level13.getD 1041 dflt) && connCheck (level13.getD 1041 dflt) &&
    !graphPlanarDecision (level13.getD 1041 dflt)) = true := by
  decide +kernel

theorem props13_1042 : (graphEndpointDecision (level13.getD 1042 dflt) && connCheck (level13.getD 1042 dflt) &&
    !graphPlanarDecision (level13.getD 1042 dflt)) = true := by
  decide +kernel

theorem props13_1043 : (graphEndpointDecision (level13.getD 1043 dflt) && connCheck (level13.getD 1043 dflt) &&
    !graphPlanarDecision (level13.getD 1043 dflt)) = true := by
  decide +kernel

theorem props13_1044 : (graphEndpointDecision (level13.getD 1044 dflt) && connCheck (level13.getD 1044 dflt) &&
    !graphPlanarDecision (level13.getD 1044 dflt)) = true := by
  decide +kernel

theorem props13_1045 : (graphEndpointDecision (level13.getD 1045 dflt) && connCheck (level13.getD 1045 dflt) &&
    !graphPlanarDecision (level13.getD 1045 dflt)) = true := by
  decide +kernel

theorem props13_1046 : (graphEndpointDecision (level13.getD 1046 dflt) && connCheck (level13.getD 1046 dflt) &&
    !graphPlanarDecision (level13.getD 1046 dflt)) = true := by
  decide +kernel

theorem props13_1047 : (graphEndpointDecision (level13.getD 1047 dflt) && connCheck (level13.getD 1047 dflt) &&
    !graphPlanarDecision (level13.getD 1047 dflt)) = true := by
  decide +kernel

theorem props13_1048 : (graphEndpointDecision (level13.getD 1048 dflt) && connCheck (level13.getD 1048 dflt) &&
    !graphPlanarDecision (level13.getD 1048 dflt)) = true := by
  decide +kernel

theorem props13_1049 : (graphEndpointDecision (level13.getD 1049 dflt) && connCheck (level13.getD 1049 dflt) &&
    !graphPlanarDecision (level13.getD 1049 dflt)) = true := by
  decide +kernel

theorem props13_chunk104 : ∀ i ∈ List.range' 1040 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 1040 ∨ i = 1041 ∨ i = 1042 ∨ i = 1043 ∨ i = 1044 ∨ i = 1045 ∨ i = 1046 ∨ i = 1047 ∨ i = 1048 ∨ i = 1049 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_1040, props13_1041, props13_1042, props13_1043, props13_1044, props13_1045, props13_1046, props13_1047, props13_1048, props13_1049]

end SymPlGH.Paper.Census
