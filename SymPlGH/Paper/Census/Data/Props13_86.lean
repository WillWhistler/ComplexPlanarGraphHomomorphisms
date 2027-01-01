module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_860 : (graphEndpointDecision (level13.getD 860 dflt) && connCheck (level13.getD 860 dflt) &&
    !graphPlanarDecision (level13.getD 860 dflt)) = true := by
  decide +kernel

theorem props13_861 : (graphEndpointDecision (level13.getD 861 dflt) && connCheck (level13.getD 861 dflt) &&
    !graphPlanarDecision (level13.getD 861 dflt)) = true := by
  decide +kernel

theorem props13_862 : (graphEndpointDecision (level13.getD 862 dflt) && connCheck (level13.getD 862 dflt) &&
    !graphPlanarDecision (level13.getD 862 dflt)) = true := by
  decide +kernel

theorem props13_863 : (graphEndpointDecision (level13.getD 863 dflt) && connCheck (level13.getD 863 dflt) &&
    !graphPlanarDecision (level13.getD 863 dflt)) = true := by
  decide +kernel

theorem props13_864 : (graphEndpointDecision (level13.getD 864 dflt) && connCheck (level13.getD 864 dflt) &&
    !graphPlanarDecision (level13.getD 864 dflt)) = true := by
  decide +kernel

theorem props13_865 : (graphEndpointDecision (level13.getD 865 dflt) && connCheck (level13.getD 865 dflt) &&
    !graphPlanarDecision (level13.getD 865 dflt)) = true := by
  decide +kernel

theorem props13_866 : (graphEndpointDecision (level13.getD 866 dflt) && connCheck (level13.getD 866 dflt) &&
    !graphPlanarDecision (level13.getD 866 dflt)) = true := by
  decide +kernel

theorem props13_867 : (graphEndpointDecision (level13.getD 867 dflt) && connCheck (level13.getD 867 dflt) &&
    !graphPlanarDecision (level13.getD 867 dflt)) = true := by
  decide +kernel

theorem props13_868 : (graphEndpointDecision (level13.getD 868 dflt) && connCheck (level13.getD 868 dflt) &&
    !graphPlanarDecision (level13.getD 868 dflt)) = true := by
  decide +kernel

theorem props13_869 : (graphEndpointDecision (level13.getD 869 dflt) && connCheck (level13.getD 869 dflt) &&
    !graphPlanarDecision (level13.getD 869 dflt)) = true := by
  decide +kernel

theorem props13_chunk86 : ∀ i ∈ List.range' 860 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 860 ∨ i = 861 ∨ i = 862 ∨ i = 863 ∨ i = 864 ∨ i = 865 ∨ i = 866 ∨ i = 867 ∨ i = 868 ∨ i = 869 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_860, props13_861, props13_862, props13_863, props13_864, props13_865, props13_866, props13_867, props13_868, props13_869]

end SymPlGH.Paper.Census
