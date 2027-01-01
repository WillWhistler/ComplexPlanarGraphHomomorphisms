module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_1020 : (graphEndpointDecision (level13.getD 1020 dflt) && connCheck (level13.getD 1020 dflt) &&
    !graphPlanarDecision (level13.getD 1020 dflt)) = true := by
  decide +kernel

theorem props13_1021 : (graphEndpointDecision (level13.getD 1021 dflt) && connCheck (level13.getD 1021 dflt) &&
    !graphPlanarDecision (level13.getD 1021 dflt)) = true := by
  decide +kernel

theorem props13_1022 : (graphEndpointDecision (level13.getD 1022 dflt) && connCheck (level13.getD 1022 dflt) &&
    !graphPlanarDecision (level13.getD 1022 dflt)) = true := by
  decide +kernel

theorem props13_1023 : (graphEndpointDecision (level13.getD 1023 dflt) && connCheck (level13.getD 1023 dflt) &&
    !graphPlanarDecision (level13.getD 1023 dflt)) = true := by
  decide +kernel

theorem props13_1024 : (graphEndpointDecision (level13.getD 1024 dflt) && connCheck (level13.getD 1024 dflt) &&
    !graphPlanarDecision (level13.getD 1024 dflt)) = true := by
  decide +kernel

theorem props13_1025 : (graphEndpointDecision (level13.getD 1025 dflt) && connCheck (level13.getD 1025 dflt) &&
    !graphPlanarDecision (level13.getD 1025 dflt)) = true := by
  decide +kernel

theorem props13_1026 : (graphEndpointDecision (level13.getD 1026 dflt) && connCheck (level13.getD 1026 dflt) &&
    !graphPlanarDecision (level13.getD 1026 dflt)) = true := by
  decide +kernel

theorem props13_1027 : (graphEndpointDecision (level13.getD 1027 dflt) && connCheck (level13.getD 1027 dflt) &&
    !graphPlanarDecision (level13.getD 1027 dflt)) = true := by
  decide +kernel

theorem props13_1028 : (graphEndpointDecision (level13.getD 1028 dflt) && connCheck (level13.getD 1028 dflt) &&
    !graphPlanarDecision (level13.getD 1028 dflt)) = true := by
  decide +kernel

theorem props13_1029 : (graphEndpointDecision (level13.getD 1029 dflt) && connCheck (level13.getD 1029 dflt) &&
    !graphPlanarDecision (level13.getD 1029 dflt)) = true := by
  decide +kernel

theorem props13_chunk102 : ∀ i ∈ List.range' 1020 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 1020 ∨ i = 1021 ∨ i = 1022 ∨ i = 1023 ∨ i = 1024 ∨ i = 1025 ∨ i = 1026 ∨ i = 1027 ∨ i = 1028 ∨ i = 1029 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_1020, props13_1021, props13_1022, props13_1023, props13_1024, props13_1025, props13_1026, props13_1027, props13_1028, props13_1029]

end SymPlGH.Paper.Census
