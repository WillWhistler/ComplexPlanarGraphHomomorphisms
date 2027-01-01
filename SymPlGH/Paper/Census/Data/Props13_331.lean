module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_3310 : (graphEndpointDecision (level13.getD 3310 dflt) && connCheck (level13.getD 3310 dflt) &&
    !graphPlanarDecision (level13.getD 3310 dflt)) = true := by
  decide +kernel

theorem props13_3311 : (graphEndpointDecision (level13.getD 3311 dflt) && connCheck (level13.getD 3311 dflt) &&
    !graphPlanarDecision (level13.getD 3311 dflt)) = true := by
  decide +kernel

theorem props13_3312 : (graphEndpointDecision (level13.getD 3312 dflt) && connCheck (level13.getD 3312 dflt) &&
    !graphPlanarDecision (level13.getD 3312 dflt)) = true := by
  decide +kernel

theorem props13_3313 : (graphEndpointDecision (level13.getD 3313 dflt) && connCheck (level13.getD 3313 dflt) &&
    !graphPlanarDecision (level13.getD 3313 dflt)) = true := by
  decide +kernel

theorem props13_3314 : (graphEndpointDecision (level13.getD 3314 dflt) && connCheck (level13.getD 3314 dflt) &&
    !graphPlanarDecision (level13.getD 3314 dflt)) = true := by
  decide +kernel

theorem props13_3315 : (graphEndpointDecision (level13.getD 3315 dflt) && connCheck (level13.getD 3315 dflt) &&
    !graphPlanarDecision (level13.getD 3315 dflt)) = true := by
  decide +kernel

theorem props13_3316 : (graphEndpointDecision (level13.getD 3316 dflt) && connCheck (level13.getD 3316 dflt) &&
    !graphPlanarDecision (level13.getD 3316 dflt)) = true := by
  decide +kernel

theorem props13_3317 : (graphEndpointDecision (level13.getD 3317 dflt) && connCheck (level13.getD 3317 dflt) &&
    !graphPlanarDecision (level13.getD 3317 dflt)) = true := by
  decide +kernel

theorem props13_3318 : (graphEndpointDecision (level13.getD 3318 dflt) && connCheck (level13.getD 3318 dflt) &&
    !graphPlanarDecision (level13.getD 3318 dflt)) = true := by
  decide +kernel

theorem props13_3319 : (graphEndpointDecision (level13.getD 3319 dflt) && connCheck (level13.getD 3319 dflt) &&
    !graphPlanarDecision (level13.getD 3319 dflt)) = true := by
  decide +kernel

theorem props13_chunk331 : ∀ i ∈ List.range' 3310 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 3310 ∨ i = 3311 ∨ i = 3312 ∨ i = 3313 ∨ i = 3314 ∨ i = 3315 ∨ i = 3316 ∨ i = 3317 ∨ i = 3318 ∨ i = 3319 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_3310, props13_3311, props13_3312, props13_3313, props13_3314, props13_3315, props13_3316, props13_3317, props13_3318, props13_3319]

end SymPlGH.Paper.Census
