module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_3550 : (graphEndpointDecision (level13.getD 3550 dflt) && connCheck (level13.getD 3550 dflt) &&
    !graphPlanarDecision (level13.getD 3550 dflt)) = true := by
  decide +kernel

theorem props13_3551 : (graphEndpointDecision (level13.getD 3551 dflt) && connCheck (level13.getD 3551 dflt) &&
    !graphPlanarDecision (level13.getD 3551 dflt)) = true := by
  decide +kernel

theorem props13_3552 : (graphEndpointDecision (level13.getD 3552 dflt) && connCheck (level13.getD 3552 dflt) &&
    !graphPlanarDecision (level13.getD 3552 dflt)) = true := by
  decide +kernel

theorem props13_3553 : (graphEndpointDecision (level13.getD 3553 dflt) && connCheck (level13.getD 3553 dflt) &&
    !graphPlanarDecision (level13.getD 3553 dflt)) = true := by
  decide +kernel

theorem props13_3554 : (graphEndpointDecision (level13.getD 3554 dflt) && connCheck (level13.getD 3554 dflt) &&
    !graphPlanarDecision (level13.getD 3554 dflt)) = true := by
  decide +kernel

theorem props13_3555 : (graphEndpointDecision (level13.getD 3555 dflt) && connCheck (level13.getD 3555 dflt) &&
    !graphPlanarDecision (level13.getD 3555 dflt)) = true := by
  decide +kernel

theorem props13_3556 : (graphEndpointDecision (level13.getD 3556 dflt) && connCheck (level13.getD 3556 dflt) &&
    !graphPlanarDecision (level13.getD 3556 dflt)) = true := by
  decide +kernel

theorem props13_3557 : (graphEndpointDecision (level13.getD 3557 dflt) && connCheck (level13.getD 3557 dflt) &&
    !graphPlanarDecision (level13.getD 3557 dflt)) = true := by
  decide +kernel

theorem props13_3558 : (graphEndpointDecision (level13.getD 3558 dflt) && connCheck (level13.getD 3558 dflt) &&
    !graphPlanarDecision (level13.getD 3558 dflt)) = true := by
  decide +kernel

theorem props13_3559 : (graphEndpointDecision (level13.getD 3559 dflt) && connCheck (level13.getD 3559 dflt) &&
    !graphPlanarDecision (level13.getD 3559 dflt)) = true := by
  decide +kernel

theorem props13_chunk355 : ∀ i ∈ List.range' 3550 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 3550 ∨ i = 3551 ∨ i = 3552 ∨ i = 3553 ∨ i = 3554 ∨ i = 3555 ∨ i = 3556 ∨ i = 3557 ∨ i = 3558 ∨ i = 3559 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_3550, props13_3551, props13_3552, props13_3553, props13_3554, props13_3555, props13_3556, props13_3557, props13_3558, props13_3559]

end SymPlGH.Paper.Census
