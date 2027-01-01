module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_2860 : (graphEndpointDecision (level13.getD 2860 dflt) && connCheck (level13.getD 2860 dflt) &&
    !graphPlanarDecision (level13.getD 2860 dflt)) = true := by
  decide +kernel

theorem props13_2861 : (graphEndpointDecision (level13.getD 2861 dflt) && connCheck (level13.getD 2861 dflt) &&
    !graphPlanarDecision (level13.getD 2861 dflt)) = true := by
  decide +kernel

theorem props13_2862 : (graphEndpointDecision (level13.getD 2862 dflt) && connCheck (level13.getD 2862 dflt) &&
    !graphPlanarDecision (level13.getD 2862 dflt)) = true := by
  decide +kernel

theorem props13_2863 : (graphEndpointDecision (level13.getD 2863 dflt) && connCheck (level13.getD 2863 dflt) &&
    !graphPlanarDecision (level13.getD 2863 dflt)) = true := by
  decide +kernel

theorem props13_2864 : (graphEndpointDecision (level13.getD 2864 dflt) && connCheck (level13.getD 2864 dflt) &&
    !graphPlanarDecision (level13.getD 2864 dflt)) = true := by
  decide +kernel

theorem props13_2865 : (graphEndpointDecision (level13.getD 2865 dflt) && connCheck (level13.getD 2865 dflt) &&
    !graphPlanarDecision (level13.getD 2865 dflt)) = true := by
  decide +kernel

theorem props13_2866 : (graphEndpointDecision (level13.getD 2866 dflt) && connCheck (level13.getD 2866 dflt) &&
    !graphPlanarDecision (level13.getD 2866 dflt)) = true := by
  decide +kernel

theorem props13_2867 : (graphEndpointDecision (level13.getD 2867 dflt) && connCheck (level13.getD 2867 dflt) &&
    !graphPlanarDecision (level13.getD 2867 dflt)) = true := by
  decide +kernel

theorem props13_2868 : (graphEndpointDecision (level13.getD 2868 dflt) && connCheck (level13.getD 2868 dflt) &&
    !graphPlanarDecision (level13.getD 2868 dflt)) = true := by
  decide +kernel

theorem props13_2869 : (graphEndpointDecision (level13.getD 2869 dflt) && connCheck (level13.getD 2869 dflt) &&
    !graphPlanarDecision (level13.getD 2869 dflt)) = true := by
  decide +kernel

theorem props13_chunk286 : ∀ i ∈ List.range' 2860 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 2860 ∨ i = 2861 ∨ i = 2862 ∨ i = 2863 ∨ i = 2864 ∨ i = 2865 ∨ i = 2866 ∨ i = 2867 ∨ i = 2868 ∨ i = 2869 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_2860, props13_2861, props13_2862, props13_2863, props13_2864, props13_2865, props13_2866, props13_2867, props13_2868, props13_2869]

end SymPlGH.Paper.Census
