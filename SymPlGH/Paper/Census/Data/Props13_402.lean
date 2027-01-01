module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_4020 : (graphEndpointDecision (level13.getD 4020 dflt) && connCheck (level13.getD 4020 dflt) &&
    !graphPlanarDecision (level13.getD 4020 dflt)) = true := by
  decide +kernel

theorem props13_4021 : (graphEndpointDecision (level13.getD 4021 dflt) && connCheck (level13.getD 4021 dflt) &&
    !graphPlanarDecision (level13.getD 4021 dflt)) = true := by
  decide +kernel

theorem props13_4022 : (graphEndpointDecision (level13.getD 4022 dflt) && connCheck (level13.getD 4022 dflt) &&
    !graphPlanarDecision (level13.getD 4022 dflt)) = true := by
  decide +kernel

theorem props13_4023 : (graphEndpointDecision (level13.getD 4023 dflt) && connCheck (level13.getD 4023 dflt) &&
    !graphPlanarDecision (level13.getD 4023 dflt)) = true := by
  decide +kernel

theorem props13_4024 : (graphEndpointDecision (level13.getD 4024 dflt) && connCheck (level13.getD 4024 dflt) &&
    !graphPlanarDecision (level13.getD 4024 dflt)) = true := by
  decide +kernel

theorem props13_4025 : (graphEndpointDecision (level13.getD 4025 dflt) && connCheck (level13.getD 4025 dflt) &&
    !graphPlanarDecision (level13.getD 4025 dflt)) = true := by
  decide +kernel

theorem props13_4026 : (graphEndpointDecision (level13.getD 4026 dflt) && connCheck (level13.getD 4026 dflt) &&
    !graphPlanarDecision (level13.getD 4026 dflt)) = true := by
  decide +kernel

theorem props13_4027 : (graphEndpointDecision (level13.getD 4027 dflt) && connCheck (level13.getD 4027 dflt) &&
    !graphPlanarDecision (level13.getD 4027 dflt)) = true := by
  decide +kernel

theorem props13_4028 : (graphEndpointDecision (level13.getD 4028 dflt) && connCheck (level13.getD 4028 dflt) &&
    !graphPlanarDecision (level13.getD 4028 dflt)) = true := by
  decide +kernel

theorem props13_4029 : (graphEndpointDecision (level13.getD 4029 dflt) && connCheck (level13.getD 4029 dflt) &&
    !graphPlanarDecision (level13.getD 4029 dflt)) = true := by
  decide +kernel

theorem props13_chunk402 : ∀ i ∈ List.range' 4020 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 4020 ∨ i = 4021 ∨ i = 4022 ∨ i = 4023 ∨ i = 4024 ∨ i = 4025 ∨ i = 4026 ∨ i = 4027 ∨ i = 4028 ∨ i = 4029 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_4020, props13_4021, props13_4022, props13_4023, props13_4024, props13_4025, props13_4026, props13_4027, props13_4028, props13_4029]

end SymPlGH.Paper.Census
