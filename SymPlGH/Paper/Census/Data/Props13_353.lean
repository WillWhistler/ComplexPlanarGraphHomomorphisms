module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_3530 : (graphEndpointDecision (level13.getD 3530 dflt) && connCheck (level13.getD 3530 dflt) &&
    !graphPlanarDecision (level13.getD 3530 dflt)) = true := by
  decide +kernel

theorem props13_3531 : (graphEndpointDecision (level13.getD 3531 dflt) && connCheck (level13.getD 3531 dflt) &&
    !graphPlanarDecision (level13.getD 3531 dflt)) = true := by
  decide +kernel

theorem props13_3532 : (graphEndpointDecision (level13.getD 3532 dflt) && connCheck (level13.getD 3532 dflt) &&
    !graphPlanarDecision (level13.getD 3532 dflt)) = true := by
  decide +kernel

theorem props13_3533 : (graphEndpointDecision (level13.getD 3533 dflt) && connCheck (level13.getD 3533 dflt) &&
    !graphPlanarDecision (level13.getD 3533 dflt)) = true := by
  decide +kernel

theorem props13_3534 : (graphEndpointDecision (level13.getD 3534 dflt) && connCheck (level13.getD 3534 dflt) &&
    !graphPlanarDecision (level13.getD 3534 dflt)) = true := by
  decide +kernel

theorem props13_3535 : (graphEndpointDecision (level13.getD 3535 dflt) && connCheck (level13.getD 3535 dflt) &&
    !graphPlanarDecision (level13.getD 3535 dflt)) = true := by
  decide +kernel

theorem props13_3536 : (graphEndpointDecision (level13.getD 3536 dflt) && connCheck (level13.getD 3536 dflt) &&
    !graphPlanarDecision (level13.getD 3536 dflt)) = true := by
  decide +kernel

theorem props13_3537 : (graphEndpointDecision (level13.getD 3537 dflt) && connCheck (level13.getD 3537 dflt) &&
    !graphPlanarDecision (level13.getD 3537 dflt)) = true := by
  decide +kernel

theorem props13_3538 : (graphEndpointDecision (level13.getD 3538 dflt) && connCheck (level13.getD 3538 dflt) &&
    !graphPlanarDecision (level13.getD 3538 dflt)) = true := by
  decide +kernel

theorem props13_3539 : (graphEndpointDecision (level13.getD 3539 dflt) && connCheck (level13.getD 3539 dflt) &&
    !graphPlanarDecision (level13.getD 3539 dflt)) = true := by
  decide +kernel

theorem props13_chunk353 : ∀ i ∈ List.range' 3530 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 3530 ∨ i = 3531 ∨ i = 3532 ∨ i = 3533 ∨ i = 3534 ∨ i = 3535 ∨ i = 3536 ∨ i = 3537 ∨ i = 3538 ∨ i = 3539 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_3530, props13_3531, props13_3532, props13_3533, props13_3534, props13_3535, props13_3536, props13_3537, props13_3538, props13_3539]

end SymPlGH.Paper.Census
