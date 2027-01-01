module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_3020 : (graphEndpointDecision (level13.getD 3020 dflt) && connCheck (level13.getD 3020 dflt) &&
    !graphPlanarDecision (level13.getD 3020 dflt)) = true := by
  decide +kernel

theorem props13_3021 : (graphEndpointDecision (level13.getD 3021 dflt) && connCheck (level13.getD 3021 dflt) &&
    !graphPlanarDecision (level13.getD 3021 dflt)) = true := by
  decide +kernel

theorem props13_3022 : (graphEndpointDecision (level13.getD 3022 dflt) && connCheck (level13.getD 3022 dflt) &&
    !graphPlanarDecision (level13.getD 3022 dflt)) = true := by
  decide +kernel

theorem props13_3023 : (graphEndpointDecision (level13.getD 3023 dflt) && connCheck (level13.getD 3023 dflt) &&
    !graphPlanarDecision (level13.getD 3023 dflt)) = true := by
  decide +kernel

theorem props13_3024 : (graphEndpointDecision (level13.getD 3024 dflt) && connCheck (level13.getD 3024 dflt) &&
    !graphPlanarDecision (level13.getD 3024 dflt)) = true := by
  decide +kernel

theorem props13_3025 : (graphEndpointDecision (level13.getD 3025 dflt) && connCheck (level13.getD 3025 dflt) &&
    !graphPlanarDecision (level13.getD 3025 dflt)) = true := by
  decide +kernel

theorem props13_3026 : (graphEndpointDecision (level13.getD 3026 dflt) && connCheck (level13.getD 3026 dflt) &&
    !graphPlanarDecision (level13.getD 3026 dflt)) = true := by
  decide +kernel

theorem props13_3027 : (graphEndpointDecision (level13.getD 3027 dflt) && connCheck (level13.getD 3027 dflt) &&
    !graphPlanarDecision (level13.getD 3027 dflt)) = true := by
  decide +kernel

theorem props13_3028 : (graphEndpointDecision (level13.getD 3028 dflt) && connCheck (level13.getD 3028 dflt) &&
    !graphPlanarDecision (level13.getD 3028 dflt)) = true := by
  decide +kernel

theorem props13_3029 : (graphEndpointDecision (level13.getD 3029 dflt) && connCheck (level13.getD 3029 dflt) &&
    !graphPlanarDecision (level13.getD 3029 dflt)) = true := by
  decide +kernel

theorem props13_chunk302 : ∀ i ∈ List.range' 3020 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 3020 ∨ i = 3021 ∨ i = 3022 ∨ i = 3023 ∨ i = 3024 ∨ i = 3025 ∨ i = 3026 ∨ i = 3027 ∨ i = 3028 ∨ i = 3029 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_3020, props13_3021, props13_3022, props13_3023, props13_3024, props13_3025, props13_3026, props13_3027, props13_3028, props13_3029]

end SymPlGH.Paper.Census
