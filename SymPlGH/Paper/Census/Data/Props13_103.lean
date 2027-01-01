module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_1030 : (graphEndpointDecision (level13.getD 1030 dflt) && connCheck (level13.getD 1030 dflt) &&
    !graphPlanarDecision (level13.getD 1030 dflt)) = true := by
  decide +kernel

theorem props13_1031 : (graphEndpointDecision (level13.getD 1031 dflt) && connCheck (level13.getD 1031 dflt) &&
    !graphPlanarDecision (level13.getD 1031 dflt)) = true := by
  decide +kernel

theorem props13_1032 : (graphEndpointDecision (level13.getD 1032 dflt) && connCheck (level13.getD 1032 dflt) &&
    !graphPlanarDecision (level13.getD 1032 dflt)) = true := by
  decide +kernel

theorem props13_1033 : (graphEndpointDecision (level13.getD 1033 dflt) && connCheck (level13.getD 1033 dflt) &&
    !graphPlanarDecision (level13.getD 1033 dflt)) = true := by
  decide +kernel

theorem props13_1034 : (graphEndpointDecision (level13.getD 1034 dflt) && connCheck (level13.getD 1034 dflt) &&
    !graphPlanarDecision (level13.getD 1034 dflt)) = true := by
  decide +kernel

theorem props13_1035 : (graphEndpointDecision (level13.getD 1035 dflt) && connCheck (level13.getD 1035 dflt) &&
    !graphPlanarDecision (level13.getD 1035 dflt)) = true := by
  decide +kernel

theorem props13_1036 : (graphEndpointDecision (level13.getD 1036 dflt) && connCheck (level13.getD 1036 dflt) &&
    !graphPlanarDecision (level13.getD 1036 dflt)) = true := by
  decide +kernel

theorem props13_1037 : (graphEndpointDecision (level13.getD 1037 dflt) && connCheck (level13.getD 1037 dflt) &&
    !graphPlanarDecision (level13.getD 1037 dflt)) = true := by
  decide +kernel

theorem props13_1038 : (graphEndpointDecision (level13.getD 1038 dflt) && connCheck (level13.getD 1038 dflt) &&
    !graphPlanarDecision (level13.getD 1038 dflt)) = true := by
  decide +kernel

theorem props13_1039 : (graphEndpointDecision (level13.getD 1039 dflt) && connCheck (level13.getD 1039 dflt) &&
    !graphPlanarDecision (level13.getD 1039 dflt)) = true := by
  decide +kernel

theorem props13_chunk103 : ∀ i ∈ List.range' 1030 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 1030 ∨ i = 1031 ∨ i = 1032 ∨ i = 1033 ∨ i = 1034 ∨ i = 1035 ∨ i = 1036 ∨ i = 1037 ∨ i = 1038 ∨ i = 1039 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_1030, props13_1031, props13_1032, props13_1033, props13_1034, props13_1035, props13_1036, props13_1037, props13_1038, props13_1039]

end SymPlGH.Paper.Census
