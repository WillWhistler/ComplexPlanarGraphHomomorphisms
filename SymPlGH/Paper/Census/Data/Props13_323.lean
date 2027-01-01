module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_3230 : (graphEndpointDecision (level13.getD 3230 dflt) && connCheck (level13.getD 3230 dflt) &&
    !graphPlanarDecision (level13.getD 3230 dflt)) = true := by
  decide +kernel

theorem props13_3231 : (graphEndpointDecision (level13.getD 3231 dflt) && connCheck (level13.getD 3231 dflt) &&
    !graphPlanarDecision (level13.getD 3231 dflt)) = true := by
  decide +kernel

theorem props13_3232 : (graphEndpointDecision (level13.getD 3232 dflt) && connCheck (level13.getD 3232 dflt) &&
    !graphPlanarDecision (level13.getD 3232 dflt)) = true := by
  decide +kernel

theorem props13_3233 : (graphEndpointDecision (level13.getD 3233 dflt) && connCheck (level13.getD 3233 dflt) &&
    !graphPlanarDecision (level13.getD 3233 dflt)) = true := by
  decide +kernel

theorem props13_3234 : (graphEndpointDecision (level13.getD 3234 dflt) && connCheck (level13.getD 3234 dflt) &&
    !graphPlanarDecision (level13.getD 3234 dflt)) = true := by
  decide +kernel

theorem props13_3235 : (graphEndpointDecision (level13.getD 3235 dflt) && connCheck (level13.getD 3235 dflt) &&
    !graphPlanarDecision (level13.getD 3235 dflt)) = true := by
  decide +kernel

theorem props13_3236 : (graphEndpointDecision (level13.getD 3236 dflt) && connCheck (level13.getD 3236 dflt) &&
    !graphPlanarDecision (level13.getD 3236 dflt)) = true := by
  decide +kernel

theorem props13_3237 : (graphEndpointDecision (level13.getD 3237 dflt) && connCheck (level13.getD 3237 dflt) &&
    !graphPlanarDecision (level13.getD 3237 dflt)) = true := by
  decide +kernel

theorem props13_3238 : (graphEndpointDecision (level13.getD 3238 dflt) && connCheck (level13.getD 3238 dflt) &&
    !graphPlanarDecision (level13.getD 3238 dflt)) = true := by
  decide +kernel

theorem props13_3239 : (graphEndpointDecision (level13.getD 3239 dflt) && connCheck (level13.getD 3239 dflt) &&
    !graphPlanarDecision (level13.getD 3239 dflt)) = true := by
  decide +kernel

theorem props13_chunk323 : ∀ i ∈ List.range' 3230 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 3230 ∨ i = 3231 ∨ i = 3232 ∨ i = 3233 ∨ i = 3234 ∨ i = 3235 ∨ i = 3236 ∨ i = 3237 ∨ i = 3238 ∨ i = 3239 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_3230, props13_3231, props13_3232, props13_3233, props13_3234, props13_3235, props13_3236, props13_3237, props13_3238, props13_3239]

end SymPlGH.Paper.Census
