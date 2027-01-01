module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_80 : (graphEndpointDecision (level13.getD 80 dflt) && connCheck (level13.getD 80 dflt) &&
    !graphPlanarDecision (level13.getD 80 dflt)) = true := by
  decide +kernel

theorem props13_81 : (graphEndpointDecision (level13.getD 81 dflt) && connCheck (level13.getD 81 dflt) &&
    !graphPlanarDecision (level13.getD 81 dflt)) = true := by
  decide +kernel

theorem props13_82 : (graphEndpointDecision (level13.getD 82 dflt) && connCheck (level13.getD 82 dflt) &&
    !graphPlanarDecision (level13.getD 82 dflt)) = true := by
  decide +kernel

theorem props13_83 : (graphEndpointDecision (level13.getD 83 dflt) && connCheck (level13.getD 83 dflt) &&
    !graphPlanarDecision (level13.getD 83 dflt)) = true := by
  decide +kernel

theorem props13_84 : (graphEndpointDecision (level13.getD 84 dflt) && connCheck (level13.getD 84 dflt) &&
    !graphPlanarDecision (level13.getD 84 dflt)) = true := by
  decide +kernel

theorem props13_85 : (graphEndpointDecision (level13.getD 85 dflt) && connCheck (level13.getD 85 dflt) &&
    !graphPlanarDecision (level13.getD 85 dflt)) = true := by
  decide +kernel

theorem props13_86 : (graphEndpointDecision (level13.getD 86 dflt) && connCheck (level13.getD 86 dflt) &&
    !graphPlanarDecision (level13.getD 86 dflt)) = true := by
  decide +kernel

theorem props13_87 : (graphEndpointDecision (level13.getD 87 dflt) && connCheck (level13.getD 87 dflt) &&
    !graphPlanarDecision (level13.getD 87 dflt)) = true := by
  decide +kernel

theorem props13_88 : (graphEndpointDecision (level13.getD 88 dflt) && connCheck (level13.getD 88 dflt) &&
    !graphPlanarDecision (level13.getD 88 dflt)) = true := by
  decide +kernel

theorem props13_89 : (graphEndpointDecision (level13.getD 89 dflt) && connCheck (level13.getD 89 dflt) &&
    !graphPlanarDecision (level13.getD 89 dflt)) = true := by
  decide +kernel

theorem props13_chunk8 : ∀ i ∈ List.range' 80 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 80 ∨ i = 81 ∨ i = 82 ∨ i = 83 ∨ i = 84 ∨ i = 85 ∨ i = 86 ∨ i = 87 ∨ i = 88 ∨ i = 89 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_80, props13_81, props13_82, props13_83, props13_84, props13_85, props13_86, props13_87, props13_88, props13_89]

end SymPlGH.Paper.Census
