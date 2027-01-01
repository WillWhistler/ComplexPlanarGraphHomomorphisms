module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_2970 : (graphEndpointDecision (level13.getD 2970 dflt) && connCheck (level13.getD 2970 dflt) &&
    !graphPlanarDecision (level13.getD 2970 dflt)) = true := by
  decide +kernel

theorem props13_2971 : (graphEndpointDecision (level13.getD 2971 dflt) && connCheck (level13.getD 2971 dflt) &&
    !graphPlanarDecision (level13.getD 2971 dflt)) = true := by
  decide +kernel

theorem props13_2972 : (graphEndpointDecision (level13.getD 2972 dflt) && connCheck (level13.getD 2972 dflt) &&
    !graphPlanarDecision (level13.getD 2972 dflt)) = true := by
  decide +kernel

theorem props13_2973 : (graphEndpointDecision (level13.getD 2973 dflt) && connCheck (level13.getD 2973 dflt) &&
    !graphPlanarDecision (level13.getD 2973 dflt)) = true := by
  decide +kernel

theorem props13_2974 : (graphEndpointDecision (level13.getD 2974 dflt) && connCheck (level13.getD 2974 dflt) &&
    !graphPlanarDecision (level13.getD 2974 dflt)) = true := by
  decide +kernel

theorem props13_2975 : (graphEndpointDecision (level13.getD 2975 dflt) && connCheck (level13.getD 2975 dflt) &&
    !graphPlanarDecision (level13.getD 2975 dflt)) = true := by
  decide +kernel

theorem props13_2976 : (graphEndpointDecision (level13.getD 2976 dflt) && connCheck (level13.getD 2976 dflt) &&
    !graphPlanarDecision (level13.getD 2976 dflt)) = true := by
  decide +kernel

theorem props13_2977 : (graphEndpointDecision (level13.getD 2977 dflt) && connCheck (level13.getD 2977 dflt) &&
    !graphPlanarDecision (level13.getD 2977 dflt)) = true := by
  decide +kernel

theorem props13_2978 : (graphEndpointDecision (level13.getD 2978 dflt) && connCheck (level13.getD 2978 dflt) &&
    !graphPlanarDecision (level13.getD 2978 dflt)) = true := by
  decide +kernel

theorem props13_2979 : (graphEndpointDecision (level13.getD 2979 dflt) && connCheck (level13.getD 2979 dflt) &&
    !graphPlanarDecision (level13.getD 2979 dflt)) = true := by
  decide +kernel

theorem props13_chunk297 : ∀ i ∈ List.range' 2970 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 2970 ∨ i = 2971 ∨ i = 2972 ∨ i = 2973 ∨ i = 2974 ∨ i = 2975 ∨ i = 2976 ∨ i = 2977 ∨ i = 2978 ∨ i = 2979 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_2970, props13_2971, props13_2972, props13_2973, props13_2974, props13_2975, props13_2976, props13_2977, props13_2978, props13_2979]

end SymPlGH.Paper.Census
