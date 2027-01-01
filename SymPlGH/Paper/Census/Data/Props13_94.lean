module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_940 : (graphEndpointDecision (level13.getD 940 dflt) && connCheck (level13.getD 940 dflt) &&
    !graphPlanarDecision (level13.getD 940 dflt)) = true := by
  decide +kernel

theorem props13_941 : (graphEndpointDecision (level13.getD 941 dflt) && connCheck (level13.getD 941 dflt) &&
    !graphPlanarDecision (level13.getD 941 dflt)) = true := by
  decide +kernel

theorem props13_942 : (graphEndpointDecision (level13.getD 942 dflt) && connCheck (level13.getD 942 dflt) &&
    !graphPlanarDecision (level13.getD 942 dflt)) = true := by
  decide +kernel

theorem props13_943 : (graphEndpointDecision (level13.getD 943 dflt) && connCheck (level13.getD 943 dflt) &&
    !graphPlanarDecision (level13.getD 943 dflt)) = true := by
  decide +kernel

theorem props13_944 : (graphEndpointDecision (level13.getD 944 dflt) && connCheck (level13.getD 944 dflt) &&
    !graphPlanarDecision (level13.getD 944 dflt)) = true := by
  decide +kernel

theorem props13_945 : (graphEndpointDecision (level13.getD 945 dflt) && connCheck (level13.getD 945 dflt) &&
    !graphPlanarDecision (level13.getD 945 dflt)) = true := by
  decide +kernel

theorem props13_946 : (graphEndpointDecision (level13.getD 946 dflt) && connCheck (level13.getD 946 dflt) &&
    !graphPlanarDecision (level13.getD 946 dflt)) = true := by
  decide +kernel

theorem props13_947 : (graphEndpointDecision (level13.getD 947 dflt) && connCheck (level13.getD 947 dflt) &&
    !graphPlanarDecision (level13.getD 947 dflt)) = true := by
  decide +kernel

theorem props13_948 : (graphEndpointDecision (level13.getD 948 dflt) && connCheck (level13.getD 948 dflt) &&
    !graphPlanarDecision (level13.getD 948 dflt)) = true := by
  decide +kernel

theorem props13_949 : (graphEndpointDecision (level13.getD 949 dflt) && connCheck (level13.getD 949 dflt) &&
    !graphPlanarDecision (level13.getD 949 dflt)) = true := by
  decide +kernel

theorem props13_chunk94 : ∀ i ∈ List.range' 940 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 940 ∨ i = 941 ∨ i = 942 ∨ i = 943 ∨ i = 944 ∨ i = 945 ∨ i = 946 ∨ i = 947 ∨ i = 948 ∨ i = 949 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_940, props13_941, props13_942, props13_943, props13_944, props13_945, props13_946, props13_947, props13_948, props13_949]

end SymPlGH.Paper.Census
