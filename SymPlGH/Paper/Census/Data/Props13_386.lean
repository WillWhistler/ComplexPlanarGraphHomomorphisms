module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_3860 : (graphEndpointDecision (level13.getD 3860 dflt) && connCheck (level13.getD 3860 dflt) &&
    !graphPlanarDecision (level13.getD 3860 dflt)) = true := by
  decide +kernel

theorem props13_3861 : (graphEndpointDecision (level13.getD 3861 dflt) && connCheck (level13.getD 3861 dflt) &&
    !graphPlanarDecision (level13.getD 3861 dflt)) = true := by
  decide +kernel

theorem props13_3862 : (graphEndpointDecision (level13.getD 3862 dflt) && connCheck (level13.getD 3862 dflt) &&
    !graphPlanarDecision (level13.getD 3862 dflt)) = true := by
  decide +kernel

theorem props13_3863 : (graphEndpointDecision (level13.getD 3863 dflt) && connCheck (level13.getD 3863 dflt) &&
    !graphPlanarDecision (level13.getD 3863 dflt)) = true := by
  decide +kernel

theorem props13_3864 : (graphEndpointDecision (level13.getD 3864 dflt) && connCheck (level13.getD 3864 dflt) &&
    !graphPlanarDecision (level13.getD 3864 dflt)) = true := by
  decide +kernel

theorem props13_3865 : (graphEndpointDecision (level13.getD 3865 dflt) && connCheck (level13.getD 3865 dflt) &&
    !graphPlanarDecision (level13.getD 3865 dflt)) = true := by
  decide +kernel

theorem props13_3866 : (graphEndpointDecision (level13.getD 3866 dflt) && connCheck (level13.getD 3866 dflt) &&
    !graphPlanarDecision (level13.getD 3866 dflt)) = true := by
  decide +kernel

theorem props13_3867 : (graphEndpointDecision (level13.getD 3867 dflt) && connCheck (level13.getD 3867 dflt) &&
    !graphPlanarDecision (level13.getD 3867 dflt)) = true := by
  decide +kernel

theorem props13_3868 : (graphEndpointDecision (level13.getD 3868 dflt) && connCheck (level13.getD 3868 dflt) &&
    !graphPlanarDecision (level13.getD 3868 dflt)) = true := by
  decide +kernel

theorem props13_3869 : (graphEndpointDecision (level13.getD 3869 dflt) && connCheck (level13.getD 3869 dflt) &&
    !graphPlanarDecision (level13.getD 3869 dflt)) = true := by
  decide +kernel

theorem props13_chunk386 : ∀ i ∈ List.range' 3860 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 3860 ∨ i = 3861 ∨ i = 3862 ∨ i = 3863 ∨ i = 3864 ∨ i = 3865 ∨ i = 3866 ∨ i = 3867 ∨ i = 3868 ∨ i = 3869 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_3860, props13_3861, props13_3862, props13_3863, props13_3864, props13_3865, props13_3866, props13_3867, props13_3868, props13_3869]

end SymPlGH.Paper.Census
