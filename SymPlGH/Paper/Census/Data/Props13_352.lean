module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_3520 : (graphEndpointDecision (level13.getD 3520 dflt) && connCheck (level13.getD 3520 dflt) &&
    !graphPlanarDecision (level13.getD 3520 dflt)) = true := by
  decide +kernel

theorem props13_3521 : (graphEndpointDecision (level13.getD 3521 dflt) && connCheck (level13.getD 3521 dflt) &&
    !graphPlanarDecision (level13.getD 3521 dflt)) = true := by
  decide +kernel

theorem props13_3522 : (graphEndpointDecision (level13.getD 3522 dflt) && connCheck (level13.getD 3522 dflt) &&
    !graphPlanarDecision (level13.getD 3522 dflt)) = true := by
  decide +kernel

theorem props13_3523 : (graphEndpointDecision (level13.getD 3523 dflt) && connCheck (level13.getD 3523 dflt) &&
    !graphPlanarDecision (level13.getD 3523 dflt)) = true := by
  decide +kernel

theorem props13_3524 : (graphEndpointDecision (level13.getD 3524 dflt) && connCheck (level13.getD 3524 dflt) &&
    !graphPlanarDecision (level13.getD 3524 dflt)) = true := by
  decide +kernel

theorem props13_3525 : (graphEndpointDecision (level13.getD 3525 dflt) && connCheck (level13.getD 3525 dflt) &&
    !graphPlanarDecision (level13.getD 3525 dflt)) = true := by
  decide +kernel

theorem props13_3526 : (graphEndpointDecision (level13.getD 3526 dflt) && connCheck (level13.getD 3526 dflt) &&
    !graphPlanarDecision (level13.getD 3526 dflt)) = true := by
  decide +kernel

theorem props13_3527 : (graphEndpointDecision (level13.getD 3527 dflt) && connCheck (level13.getD 3527 dflt) &&
    !graphPlanarDecision (level13.getD 3527 dflt)) = true := by
  decide +kernel

theorem props13_3528 : (graphEndpointDecision (level13.getD 3528 dflt) && connCheck (level13.getD 3528 dflt) &&
    !graphPlanarDecision (level13.getD 3528 dflt)) = true := by
  decide +kernel

theorem props13_3529 : (graphEndpointDecision (level13.getD 3529 dflt) && connCheck (level13.getD 3529 dflt) &&
    !graphPlanarDecision (level13.getD 3529 dflt)) = true := by
  decide +kernel

theorem props13_chunk352 : ∀ i ∈ List.range' 3520 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 3520 ∨ i = 3521 ∨ i = 3522 ∨ i = 3523 ∨ i = 3524 ∨ i = 3525 ∨ i = 3526 ∨ i = 3527 ∨ i = 3528 ∨ i = 3529 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_3520, props13_3521, props13_3522, props13_3523, props13_3524, props13_3525, props13_3526, props13_3527, props13_3528, props13_3529]

end SymPlGH.Paper.Census
