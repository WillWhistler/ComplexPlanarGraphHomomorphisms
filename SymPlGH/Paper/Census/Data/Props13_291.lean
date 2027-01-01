module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_2910 : (graphEndpointDecision (level13.getD 2910 dflt) && connCheck (level13.getD 2910 dflt) &&
    !graphPlanarDecision (level13.getD 2910 dflt)) = true := by
  decide +kernel

theorem props13_2911 : (graphEndpointDecision (level13.getD 2911 dflt) && connCheck (level13.getD 2911 dflt) &&
    !graphPlanarDecision (level13.getD 2911 dflt)) = true := by
  decide +kernel

theorem props13_2912 : (graphEndpointDecision (level13.getD 2912 dflt) && connCheck (level13.getD 2912 dflt) &&
    !graphPlanarDecision (level13.getD 2912 dflt)) = true := by
  decide +kernel

theorem props13_2913 : (graphEndpointDecision (level13.getD 2913 dflt) && connCheck (level13.getD 2913 dflt) &&
    !graphPlanarDecision (level13.getD 2913 dflt)) = true := by
  decide +kernel

theorem props13_2914 : (graphEndpointDecision (level13.getD 2914 dflt) && connCheck (level13.getD 2914 dflt) &&
    !graphPlanarDecision (level13.getD 2914 dflt)) = true := by
  decide +kernel

theorem props13_2915 : (graphEndpointDecision (level13.getD 2915 dflt) && connCheck (level13.getD 2915 dflt) &&
    !graphPlanarDecision (level13.getD 2915 dflt)) = true := by
  decide +kernel

theorem props13_2916 : (graphEndpointDecision (level13.getD 2916 dflt) && connCheck (level13.getD 2916 dflt) &&
    !graphPlanarDecision (level13.getD 2916 dflt)) = true := by
  decide +kernel

theorem props13_2917 : (graphEndpointDecision (level13.getD 2917 dflt) && connCheck (level13.getD 2917 dflt) &&
    !graphPlanarDecision (level13.getD 2917 dflt)) = true := by
  decide +kernel

theorem props13_2918 : (graphEndpointDecision (level13.getD 2918 dflt) && connCheck (level13.getD 2918 dflt) &&
    !graphPlanarDecision (level13.getD 2918 dflt)) = true := by
  decide +kernel

theorem props13_2919 : (graphEndpointDecision (level13.getD 2919 dflt) && connCheck (level13.getD 2919 dflt) &&
    !graphPlanarDecision (level13.getD 2919 dflt)) = true := by
  decide +kernel

theorem props13_chunk291 : ∀ i ∈ List.range' 2910 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 2910 ∨ i = 2911 ∨ i = 2912 ∨ i = 2913 ∨ i = 2914 ∨ i = 2915 ∨ i = 2916 ∨ i = 2917 ∨ i = 2918 ∨ i = 2919 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_2910, props13_2911, props13_2912, props13_2913, props13_2914, props13_2915, props13_2916, props13_2917, props13_2918, props13_2919]

end SymPlGH.Paper.Census
