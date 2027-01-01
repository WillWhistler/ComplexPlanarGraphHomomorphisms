module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_3430 : (graphEndpointDecision (level13.getD 3430 dflt) && connCheck (level13.getD 3430 dflt) &&
    !graphPlanarDecision (level13.getD 3430 dflt)) = true := by
  decide +kernel

theorem props13_3431 : (graphEndpointDecision (level13.getD 3431 dflt) && connCheck (level13.getD 3431 dflt) &&
    !graphPlanarDecision (level13.getD 3431 dflt)) = true := by
  decide +kernel

theorem props13_3432 : (graphEndpointDecision (level13.getD 3432 dflt) && connCheck (level13.getD 3432 dflt) &&
    !graphPlanarDecision (level13.getD 3432 dflt)) = true := by
  decide +kernel

theorem props13_3433 : (graphEndpointDecision (level13.getD 3433 dflt) && connCheck (level13.getD 3433 dflt) &&
    !graphPlanarDecision (level13.getD 3433 dflt)) = true := by
  decide +kernel

theorem props13_3434 : (graphEndpointDecision (level13.getD 3434 dflt) && connCheck (level13.getD 3434 dflt) &&
    !graphPlanarDecision (level13.getD 3434 dflt)) = true := by
  decide +kernel

theorem props13_3435 : (graphEndpointDecision (level13.getD 3435 dflt) && connCheck (level13.getD 3435 dflt) &&
    !graphPlanarDecision (level13.getD 3435 dflt)) = true := by
  decide +kernel

theorem props13_3436 : (graphEndpointDecision (level13.getD 3436 dflt) && connCheck (level13.getD 3436 dflt) &&
    !graphPlanarDecision (level13.getD 3436 dflt)) = true := by
  decide +kernel

theorem props13_3437 : (graphEndpointDecision (level13.getD 3437 dflt) && connCheck (level13.getD 3437 dflt) &&
    !graphPlanarDecision (level13.getD 3437 dflt)) = true := by
  decide +kernel

theorem props13_3438 : (graphEndpointDecision (level13.getD 3438 dflt) && connCheck (level13.getD 3438 dflt) &&
    !graphPlanarDecision (level13.getD 3438 dflt)) = true := by
  decide +kernel

theorem props13_3439 : (graphEndpointDecision (level13.getD 3439 dflt) && connCheck (level13.getD 3439 dflt) &&
    !graphPlanarDecision (level13.getD 3439 dflt)) = true := by
  decide +kernel

theorem props13_chunk343 : ∀ i ∈ List.range' 3430 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 3430 ∨ i = 3431 ∨ i = 3432 ∨ i = 3433 ∨ i = 3434 ∨ i = 3435 ∨ i = 3436 ∨ i = 3437 ∨ i = 3438 ∨ i = 3439 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_3430, props13_3431, props13_3432, props13_3433, props13_3434, props13_3435, props13_3436, props13_3437, props13_3438, props13_3439]

end SymPlGH.Paper.Census
