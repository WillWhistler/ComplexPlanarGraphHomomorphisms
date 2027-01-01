module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_950 : (graphEndpointDecision (level13.getD 950 dflt) && connCheck (level13.getD 950 dflt) &&
    !graphPlanarDecision (level13.getD 950 dflt)) = true := by
  decide +kernel

theorem props13_951 : (graphEndpointDecision (level13.getD 951 dflt) && connCheck (level13.getD 951 dflt) &&
    !graphPlanarDecision (level13.getD 951 dflt)) = true := by
  decide +kernel

theorem props13_952 : (graphEndpointDecision (level13.getD 952 dflt) && connCheck (level13.getD 952 dflt) &&
    !graphPlanarDecision (level13.getD 952 dflt)) = true := by
  decide +kernel

theorem props13_953 : (graphEndpointDecision (level13.getD 953 dflt) && connCheck (level13.getD 953 dflt) &&
    !graphPlanarDecision (level13.getD 953 dflt)) = true := by
  decide +kernel

theorem props13_954 : (graphEndpointDecision (level13.getD 954 dflt) && connCheck (level13.getD 954 dflt) &&
    !graphPlanarDecision (level13.getD 954 dflt)) = true := by
  decide +kernel

theorem props13_955 : (graphEndpointDecision (level13.getD 955 dflt) && connCheck (level13.getD 955 dflt) &&
    !graphPlanarDecision (level13.getD 955 dflt)) = true := by
  decide +kernel

theorem props13_956 : (graphEndpointDecision (level13.getD 956 dflt) && connCheck (level13.getD 956 dflt) &&
    !graphPlanarDecision (level13.getD 956 dflt)) = true := by
  decide +kernel

theorem props13_957 : (graphEndpointDecision (level13.getD 957 dflt) && connCheck (level13.getD 957 dflt) &&
    !graphPlanarDecision (level13.getD 957 dflt)) = true := by
  decide +kernel

theorem props13_958 : (graphEndpointDecision (level13.getD 958 dflt) && connCheck (level13.getD 958 dflt) &&
    !graphPlanarDecision (level13.getD 958 dflt)) = true := by
  decide +kernel

theorem props13_959 : (graphEndpointDecision (level13.getD 959 dflt) && connCheck (level13.getD 959 dflt) &&
    !graphPlanarDecision (level13.getD 959 dflt)) = true := by
  decide +kernel

theorem props13_chunk95 : ∀ i ∈ List.range' 950 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 950 ∨ i = 951 ∨ i = 952 ∨ i = 953 ∨ i = 954 ∨ i = 955 ∨ i = 956 ∨ i = 957 ∨ i = 958 ∨ i = 959 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_950, props13_951, props13_952, props13_953, props13_954, props13_955, props13_956, props13_957, props13_958, props13_959]

end SymPlGH.Paper.Census
