module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_3320 : (graphEndpointDecision (level13.getD 3320 dflt) && connCheck (level13.getD 3320 dflt) &&
    !graphPlanarDecision (level13.getD 3320 dflt)) = true := by
  decide +kernel

theorem props13_3321 : (graphEndpointDecision (level13.getD 3321 dflt) && connCheck (level13.getD 3321 dflt) &&
    !graphPlanarDecision (level13.getD 3321 dflt)) = true := by
  decide +kernel

theorem props13_3322 : (graphEndpointDecision (level13.getD 3322 dflt) && connCheck (level13.getD 3322 dflt) &&
    !graphPlanarDecision (level13.getD 3322 dflt)) = true := by
  decide +kernel

theorem props13_3323 : (graphEndpointDecision (level13.getD 3323 dflt) && connCheck (level13.getD 3323 dflt) &&
    !graphPlanarDecision (level13.getD 3323 dflt)) = true := by
  decide +kernel

theorem props13_3324 : (graphEndpointDecision (level13.getD 3324 dflt) && connCheck (level13.getD 3324 dflt) &&
    !graphPlanarDecision (level13.getD 3324 dflt)) = true := by
  decide +kernel

theorem props13_3325 : (graphEndpointDecision (level13.getD 3325 dflt) && connCheck (level13.getD 3325 dflt) &&
    !graphPlanarDecision (level13.getD 3325 dflt)) = true := by
  decide +kernel

theorem props13_3326 : (graphEndpointDecision (level13.getD 3326 dflt) && connCheck (level13.getD 3326 dflt) &&
    !graphPlanarDecision (level13.getD 3326 dflt)) = true := by
  decide +kernel

theorem props13_3327 : (graphEndpointDecision (level13.getD 3327 dflt) && connCheck (level13.getD 3327 dflt) &&
    !graphPlanarDecision (level13.getD 3327 dflt)) = true := by
  decide +kernel

theorem props13_3328 : (graphEndpointDecision (level13.getD 3328 dflt) && connCheck (level13.getD 3328 dflt) &&
    !graphPlanarDecision (level13.getD 3328 dflt)) = true := by
  decide +kernel

theorem props13_3329 : (graphEndpointDecision (level13.getD 3329 dflt) && connCheck (level13.getD 3329 dflt) &&
    !graphPlanarDecision (level13.getD 3329 dflt)) = true := by
  decide +kernel

theorem props13_chunk332 : ∀ i ∈ List.range' 3320 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 3320 ∨ i = 3321 ∨ i = 3322 ∨ i = 3323 ∨ i = 3324 ∨ i = 3325 ∨ i = 3326 ∨ i = 3327 ∨ i = 3328 ∨ i = 3329 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_3320, props13_3321, props13_3322, props13_3323, props13_3324, props13_3325, props13_3326, props13_3327, props13_3328, props13_3329]

end SymPlGH.Paper.Census
