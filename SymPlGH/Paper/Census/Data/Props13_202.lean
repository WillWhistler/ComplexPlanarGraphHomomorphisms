module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_2020 : (graphEndpointDecision (level13.getD 2020 dflt) && connCheck (level13.getD 2020 dflt) &&
    !graphPlanarDecision (level13.getD 2020 dflt)) = true := by
  decide +kernel

theorem props13_2021 : (graphEndpointDecision (level13.getD 2021 dflt) && connCheck (level13.getD 2021 dflt) &&
    !graphPlanarDecision (level13.getD 2021 dflt)) = true := by
  decide +kernel

theorem props13_2022 : (graphEndpointDecision (level13.getD 2022 dflt) && connCheck (level13.getD 2022 dflt) &&
    !graphPlanarDecision (level13.getD 2022 dflt)) = true := by
  decide +kernel

theorem props13_2023 : (graphEndpointDecision (level13.getD 2023 dflt) && connCheck (level13.getD 2023 dflt) &&
    !graphPlanarDecision (level13.getD 2023 dflt)) = true := by
  decide +kernel

theorem props13_2024 : (graphEndpointDecision (level13.getD 2024 dflt) && connCheck (level13.getD 2024 dflt) &&
    !graphPlanarDecision (level13.getD 2024 dflt)) = true := by
  decide +kernel

theorem props13_2025 : (graphEndpointDecision (level13.getD 2025 dflt) && connCheck (level13.getD 2025 dflt) &&
    !graphPlanarDecision (level13.getD 2025 dflt)) = true := by
  decide +kernel

theorem props13_2026 : (graphEndpointDecision (level13.getD 2026 dflt) && connCheck (level13.getD 2026 dflt) &&
    !graphPlanarDecision (level13.getD 2026 dflt)) = true := by
  decide +kernel

theorem props13_2027 : (graphEndpointDecision (level13.getD 2027 dflt) && connCheck (level13.getD 2027 dflt) &&
    !graphPlanarDecision (level13.getD 2027 dflt)) = true := by
  decide +kernel

theorem props13_2028 : (graphEndpointDecision (level13.getD 2028 dflt) && connCheck (level13.getD 2028 dflt) &&
    !graphPlanarDecision (level13.getD 2028 dflt)) = true := by
  decide +kernel

theorem props13_2029 : (graphEndpointDecision (level13.getD 2029 dflt) && connCheck (level13.getD 2029 dflt) &&
    !graphPlanarDecision (level13.getD 2029 dflt)) = true := by
  decide +kernel

theorem props13_chunk202 : ∀ i ∈ List.range' 2020 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 2020 ∨ i = 2021 ∨ i = 2022 ∨ i = 2023 ∨ i = 2024 ∨ i = 2025 ∨ i = 2026 ∨ i = 2027 ∨ i = 2028 ∨ i = 2029 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_2020, props13_2021, props13_2022, props13_2023, props13_2024, props13_2025, props13_2026, props13_2027, props13_2028, props13_2029]

end SymPlGH.Paper.Census
