module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_2960 : (graphEndpointDecision (level13.getD 2960 dflt) && connCheck (level13.getD 2960 dflt) &&
    !graphPlanarDecision (level13.getD 2960 dflt)) = true := by
  decide +kernel

theorem props13_2961 : (graphEndpointDecision (level13.getD 2961 dflt) && connCheck (level13.getD 2961 dflt) &&
    !graphPlanarDecision (level13.getD 2961 dflt)) = true := by
  decide +kernel

theorem props13_2962 : (graphEndpointDecision (level13.getD 2962 dflt) && connCheck (level13.getD 2962 dflt) &&
    !graphPlanarDecision (level13.getD 2962 dflt)) = true := by
  decide +kernel

theorem props13_2963 : (graphEndpointDecision (level13.getD 2963 dflt) && connCheck (level13.getD 2963 dflt) &&
    !graphPlanarDecision (level13.getD 2963 dflt)) = true := by
  decide +kernel

theorem props13_2964 : (graphEndpointDecision (level13.getD 2964 dflt) && connCheck (level13.getD 2964 dflt) &&
    !graphPlanarDecision (level13.getD 2964 dflt)) = true := by
  decide +kernel

theorem props13_2965 : (graphEndpointDecision (level13.getD 2965 dflt) && connCheck (level13.getD 2965 dflt) &&
    !graphPlanarDecision (level13.getD 2965 dflt)) = true := by
  decide +kernel

theorem props13_2966 : (graphEndpointDecision (level13.getD 2966 dflt) && connCheck (level13.getD 2966 dflt) &&
    !graphPlanarDecision (level13.getD 2966 dflt)) = true := by
  decide +kernel

theorem props13_2967 : (graphEndpointDecision (level13.getD 2967 dflt) && connCheck (level13.getD 2967 dflt) &&
    !graphPlanarDecision (level13.getD 2967 dflt)) = true := by
  decide +kernel

theorem props13_2968 : (graphEndpointDecision (level13.getD 2968 dflt) && connCheck (level13.getD 2968 dflt) &&
    !graphPlanarDecision (level13.getD 2968 dflt)) = true := by
  decide +kernel

theorem props13_2969 : (graphEndpointDecision (level13.getD 2969 dflt) && connCheck (level13.getD 2969 dflt) &&
    !graphPlanarDecision (level13.getD 2969 dflt)) = true := by
  decide +kernel

theorem props13_chunk296 : ∀ i ∈ List.range' 2960 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 2960 ∨ i = 2961 ∨ i = 2962 ∨ i = 2963 ∨ i = 2964 ∨ i = 2965 ∨ i = 2966 ∨ i = 2967 ∨ i = 2968 ∨ i = 2969 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_2960, props13_2961, props13_2962, props13_2963, props13_2964, props13_2965, props13_2966, props13_2967, props13_2968, props13_2969]

end SymPlGH.Paper.Census
