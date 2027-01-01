module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_3350 : (graphEndpointDecision (level13.getD 3350 dflt) && connCheck (level13.getD 3350 dflt) &&
    !graphPlanarDecision (level13.getD 3350 dflt)) = true := by
  decide +kernel

theorem props13_3351 : (graphEndpointDecision (level13.getD 3351 dflt) && connCheck (level13.getD 3351 dflt) &&
    !graphPlanarDecision (level13.getD 3351 dflt)) = true := by
  decide +kernel

theorem props13_3352 : (graphEndpointDecision (level13.getD 3352 dflt) && connCheck (level13.getD 3352 dflt) &&
    !graphPlanarDecision (level13.getD 3352 dflt)) = true := by
  decide +kernel

theorem props13_3353 : (graphEndpointDecision (level13.getD 3353 dflt) && connCheck (level13.getD 3353 dflt) &&
    !graphPlanarDecision (level13.getD 3353 dflt)) = true := by
  decide +kernel

theorem props13_3354 : (graphEndpointDecision (level13.getD 3354 dflt) && connCheck (level13.getD 3354 dflt) &&
    !graphPlanarDecision (level13.getD 3354 dflt)) = true := by
  decide +kernel

theorem props13_3355 : (graphEndpointDecision (level13.getD 3355 dflt) && connCheck (level13.getD 3355 dflt) &&
    !graphPlanarDecision (level13.getD 3355 dflt)) = true := by
  decide +kernel

theorem props13_3356 : (graphEndpointDecision (level13.getD 3356 dflt) && connCheck (level13.getD 3356 dflt) &&
    !graphPlanarDecision (level13.getD 3356 dflt)) = true := by
  decide +kernel

theorem props13_3357 : (graphEndpointDecision (level13.getD 3357 dflt) && connCheck (level13.getD 3357 dflt) &&
    !graphPlanarDecision (level13.getD 3357 dflt)) = true := by
  decide +kernel

theorem props13_3358 : (graphEndpointDecision (level13.getD 3358 dflt) && connCheck (level13.getD 3358 dflt) &&
    !graphPlanarDecision (level13.getD 3358 dflt)) = true := by
  decide +kernel

theorem props13_3359 : (graphEndpointDecision (level13.getD 3359 dflt) && connCheck (level13.getD 3359 dflt) &&
    !graphPlanarDecision (level13.getD 3359 dflt)) = true := by
  decide +kernel

theorem props13_chunk335 : ∀ i ∈ List.range' 3350 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 3350 ∨ i = 3351 ∨ i = 3352 ∨ i = 3353 ∨ i = 3354 ∨ i = 3355 ∨ i = 3356 ∨ i = 3357 ∨ i = 3358 ∨ i = 3359 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_3350, props13_3351, props13_3352, props13_3353, props13_3354, props13_3355, props13_3356, props13_3357, props13_3358, props13_3359]

end SymPlGH.Paper.Census
