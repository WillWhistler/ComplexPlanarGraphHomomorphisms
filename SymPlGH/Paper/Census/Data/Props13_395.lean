module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_3950 : (graphEndpointDecision (level13.getD 3950 dflt) && connCheck (level13.getD 3950 dflt) &&
    !graphPlanarDecision (level13.getD 3950 dflt)) = true := by
  decide +kernel

theorem props13_3951 : (graphEndpointDecision (level13.getD 3951 dflt) && connCheck (level13.getD 3951 dflt) &&
    !graphPlanarDecision (level13.getD 3951 dflt)) = true := by
  decide +kernel

theorem props13_3952 : (graphEndpointDecision (level13.getD 3952 dflt) && connCheck (level13.getD 3952 dflt) &&
    !graphPlanarDecision (level13.getD 3952 dflt)) = true := by
  decide +kernel

theorem props13_3953 : (graphEndpointDecision (level13.getD 3953 dflt) && connCheck (level13.getD 3953 dflt) &&
    !graphPlanarDecision (level13.getD 3953 dflt)) = true := by
  decide +kernel

theorem props13_3954 : (graphEndpointDecision (level13.getD 3954 dflt) && connCheck (level13.getD 3954 dflt) &&
    !graphPlanarDecision (level13.getD 3954 dflt)) = true := by
  decide +kernel

theorem props13_3955 : (graphEndpointDecision (level13.getD 3955 dflt) && connCheck (level13.getD 3955 dflt) &&
    !graphPlanarDecision (level13.getD 3955 dflt)) = true := by
  decide +kernel

theorem props13_3956 : (graphEndpointDecision (level13.getD 3956 dflt) && connCheck (level13.getD 3956 dflt) &&
    !graphPlanarDecision (level13.getD 3956 dflt)) = true := by
  decide +kernel

theorem props13_3957 : (graphEndpointDecision (level13.getD 3957 dflt) && connCheck (level13.getD 3957 dflt) &&
    !graphPlanarDecision (level13.getD 3957 dflt)) = true := by
  decide +kernel

theorem props13_3958 : (graphEndpointDecision (level13.getD 3958 dflt) && connCheck (level13.getD 3958 dflt) &&
    !graphPlanarDecision (level13.getD 3958 dflt)) = true := by
  decide +kernel

theorem props13_3959 : (graphEndpointDecision (level13.getD 3959 dflt) && connCheck (level13.getD 3959 dflt) &&
    !graphPlanarDecision (level13.getD 3959 dflt)) = true := by
  decide +kernel

theorem props13_chunk395 : ∀ i ∈ List.range' 3950 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 3950 ∨ i = 3951 ∨ i = 3952 ∨ i = 3953 ∨ i = 3954 ∨ i = 3955 ∨ i = 3956 ∨ i = 3957 ∨ i = 3958 ∨ i = 3959 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_3950, props13_3951, props13_3952, props13_3953, props13_3954, props13_3955, props13_3956, props13_3957, props13_3958, props13_3959]

end SymPlGH.Paper.Census
