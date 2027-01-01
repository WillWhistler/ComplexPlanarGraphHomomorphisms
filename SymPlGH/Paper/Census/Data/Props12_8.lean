module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props12_80 : (graphEndpointDecision (level12.getD 80 dflt) && connCheck (level12.getD 80 dflt) &&
    !graphPlanarDecision (level12.getD 80 dflt)) = true := by
  decide +kernel

theorem props12_81 : (graphEndpointDecision (level12.getD 81 dflt) && connCheck (level12.getD 81 dflt) &&
    !graphPlanarDecision (level12.getD 81 dflt)) = true := by
  decide +kernel

theorem props12_82 : (graphEndpointDecision (level12.getD 82 dflt) && connCheck (level12.getD 82 dflt) &&
    !graphPlanarDecision (level12.getD 82 dflt)) = true := by
  decide +kernel

theorem props12_83 : (graphEndpointDecision (level12.getD 83 dflt) && connCheck (level12.getD 83 dflt) &&
    !graphPlanarDecision (level12.getD 83 dflt)) = true := by
  decide +kernel

theorem props12_84 : (graphEndpointDecision (level12.getD 84 dflt) && connCheck (level12.getD 84 dflt) &&
    !graphPlanarDecision (level12.getD 84 dflt)) = true := by
  decide +kernel

theorem props12_85 : (graphEndpointDecision (level12.getD 85 dflt) && connCheck (level12.getD 85 dflt) &&
    !graphPlanarDecision (level12.getD 85 dflt)) = true := by
  decide +kernel

theorem props12_86 : (graphEndpointDecision (level12.getD 86 dflt) && connCheck (level12.getD 86 dflt) &&
    !graphPlanarDecision (level12.getD 86 dflt)) = true := by
  decide +kernel

theorem props12_87 : (graphEndpointDecision (level12.getD 87 dflt) && connCheck (level12.getD 87 dflt) &&
    !graphPlanarDecision (level12.getD 87 dflt)) = true := by
  decide +kernel

theorem props12_88 : (graphEndpointDecision (level12.getD 88 dflt) && connCheck (level12.getD 88 dflt) &&
    !graphPlanarDecision (level12.getD 88 dflt)) = true := by
  decide +kernel

theorem props12_89 : (graphEndpointDecision (level12.getD 89 dflt) && connCheck (level12.getD 89 dflt) &&
    !graphPlanarDecision (level12.getD 89 dflt)) = true := by
  decide +kernel

theorem props12_chunk8 : ∀ i ∈ List.range' 80 10, (graphEndpointDecision (level12.getD i dflt) && connCheck (level12.getD i dflt) &&
    !graphPlanarDecision (level12.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 80 ∨ i = 81 ∨ i = 82 ∨ i = 83 ∨ i = 84 ∨ i = 85 ∨ i = 86 ∨ i = 87 ∨ i = 88 ∨ i = 89 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props12_80, props12_81, props12_82, props12_83, props12_84, props12_85, props12_86, props12_87, props12_88, props12_89]

end SymPlGH.Paper.Census
