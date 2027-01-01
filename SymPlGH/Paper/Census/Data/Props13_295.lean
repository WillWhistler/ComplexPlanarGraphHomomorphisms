module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_2950 : (graphEndpointDecision (level13.getD 2950 dflt) && connCheck (level13.getD 2950 dflt) &&
    !graphPlanarDecision (level13.getD 2950 dflt)) = true := by
  decide +kernel

theorem props13_2951 : (graphEndpointDecision (level13.getD 2951 dflt) && connCheck (level13.getD 2951 dflt) &&
    !graphPlanarDecision (level13.getD 2951 dflt)) = true := by
  decide +kernel

theorem props13_2952 : (graphEndpointDecision (level13.getD 2952 dflt) && connCheck (level13.getD 2952 dflt) &&
    !graphPlanarDecision (level13.getD 2952 dflt)) = true := by
  decide +kernel

theorem props13_2953 : (graphEndpointDecision (level13.getD 2953 dflt) && connCheck (level13.getD 2953 dflt) &&
    !graphPlanarDecision (level13.getD 2953 dflt)) = true := by
  decide +kernel

theorem props13_2954 : (graphEndpointDecision (level13.getD 2954 dflt) && connCheck (level13.getD 2954 dflt) &&
    !graphPlanarDecision (level13.getD 2954 dflt)) = true := by
  decide +kernel

theorem props13_2955 : (graphEndpointDecision (level13.getD 2955 dflt) && connCheck (level13.getD 2955 dflt) &&
    !graphPlanarDecision (level13.getD 2955 dflt)) = true := by
  decide +kernel

theorem props13_2956 : (graphEndpointDecision (level13.getD 2956 dflt) && connCheck (level13.getD 2956 dflt) &&
    !graphPlanarDecision (level13.getD 2956 dflt)) = true := by
  decide +kernel

theorem props13_2957 : (graphEndpointDecision (level13.getD 2957 dflt) && connCheck (level13.getD 2957 dflt) &&
    !graphPlanarDecision (level13.getD 2957 dflt)) = true := by
  decide +kernel

theorem props13_2958 : (graphEndpointDecision (level13.getD 2958 dflt) && connCheck (level13.getD 2958 dflt) &&
    !graphPlanarDecision (level13.getD 2958 dflt)) = true := by
  decide +kernel

theorem props13_2959 : (graphEndpointDecision (level13.getD 2959 dflt) && connCheck (level13.getD 2959 dflt) &&
    !graphPlanarDecision (level13.getD 2959 dflt)) = true := by
  decide +kernel

theorem props13_chunk295 : ∀ i ∈ List.range' 2950 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 2950 ∨ i = 2951 ∨ i = 2952 ∨ i = 2953 ∨ i = 2954 ∨ i = 2955 ∨ i = 2956 ∨ i = 2957 ∨ i = 2958 ∨ i = 2959 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_2950, props13_2951, props13_2952, props13_2953, props13_2954, props13_2955, props13_2956, props13_2957, props13_2958, props13_2959]

end SymPlGH.Paper.Census
