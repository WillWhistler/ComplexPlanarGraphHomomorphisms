module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_3940 : (graphEndpointDecision (level13.getD 3940 dflt) && connCheck (level13.getD 3940 dflt) &&
    !graphPlanarDecision (level13.getD 3940 dflt)) = true := by
  decide +kernel

theorem props13_3941 : (graphEndpointDecision (level13.getD 3941 dflt) && connCheck (level13.getD 3941 dflt) &&
    !graphPlanarDecision (level13.getD 3941 dflt)) = true := by
  decide +kernel

theorem props13_3942 : (graphEndpointDecision (level13.getD 3942 dflt) && connCheck (level13.getD 3942 dflt) &&
    !graphPlanarDecision (level13.getD 3942 dflt)) = true := by
  decide +kernel

theorem props13_3943 : (graphEndpointDecision (level13.getD 3943 dflt) && connCheck (level13.getD 3943 dflt) &&
    !graphPlanarDecision (level13.getD 3943 dflt)) = true := by
  decide +kernel

theorem props13_3944 : (graphEndpointDecision (level13.getD 3944 dflt) && connCheck (level13.getD 3944 dflt) &&
    !graphPlanarDecision (level13.getD 3944 dflt)) = true := by
  decide +kernel

theorem props13_3945 : (graphEndpointDecision (level13.getD 3945 dflt) && connCheck (level13.getD 3945 dflt) &&
    !graphPlanarDecision (level13.getD 3945 dflt)) = true := by
  decide +kernel

theorem props13_3946 : (graphEndpointDecision (level13.getD 3946 dflt) && connCheck (level13.getD 3946 dflt) &&
    !graphPlanarDecision (level13.getD 3946 dflt)) = true := by
  decide +kernel

theorem props13_3947 : (graphEndpointDecision (level13.getD 3947 dflt) && connCheck (level13.getD 3947 dflt) &&
    !graphPlanarDecision (level13.getD 3947 dflt)) = true := by
  decide +kernel

theorem props13_3948 : (graphEndpointDecision (level13.getD 3948 dflt) && connCheck (level13.getD 3948 dflt) &&
    !graphPlanarDecision (level13.getD 3948 dflt)) = true := by
  decide +kernel

theorem props13_3949 : (graphEndpointDecision (level13.getD 3949 dflt) && connCheck (level13.getD 3949 dflt) &&
    !graphPlanarDecision (level13.getD 3949 dflt)) = true := by
  decide +kernel

theorem props13_chunk394 : ∀ i ∈ List.range' 3940 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 3940 ∨ i = 3941 ∨ i = 3942 ∨ i = 3943 ∨ i = 3944 ∨ i = 3945 ∨ i = 3946 ∨ i = 3947 ∨ i = 3948 ∨ i = 3949 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_3940, props13_3941, props13_3942, props13_3943, props13_3944, props13_3945, props13_3946, props13_3947, props13_3948, props13_3949]

end SymPlGH.Paper.Census
