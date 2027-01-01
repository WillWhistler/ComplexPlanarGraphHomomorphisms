module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_3600 : (graphEndpointDecision (level13.getD 3600 dflt) && connCheck (level13.getD 3600 dflt) &&
    !graphPlanarDecision (level13.getD 3600 dflt)) = true := by
  decide +kernel

theorem props13_3601 : (graphEndpointDecision (level13.getD 3601 dflt) && connCheck (level13.getD 3601 dflt) &&
    !graphPlanarDecision (level13.getD 3601 dflt)) = true := by
  decide +kernel

theorem props13_3602 : (graphEndpointDecision (level13.getD 3602 dflt) && connCheck (level13.getD 3602 dflt) &&
    !graphPlanarDecision (level13.getD 3602 dflt)) = true := by
  decide +kernel

theorem props13_3603 : (graphEndpointDecision (level13.getD 3603 dflt) && connCheck (level13.getD 3603 dflt) &&
    !graphPlanarDecision (level13.getD 3603 dflt)) = true := by
  decide +kernel

theorem props13_3604 : (graphEndpointDecision (level13.getD 3604 dflt) && connCheck (level13.getD 3604 dflt) &&
    !graphPlanarDecision (level13.getD 3604 dflt)) = true := by
  decide +kernel

theorem props13_3605 : (graphEndpointDecision (level13.getD 3605 dflt) && connCheck (level13.getD 3605 dflt) &&
    !graphPlanarDecision (level13.getD 3605 dflt)) = true := by
  decide +kernel

theorem props13_3606 : (graphEndpointDecision (level13.getD 3606 dflt) && connCheck (level13.getD 3606 dflt) &&
    !graphPlanarDecision (level13.getD 3606 dflt)) = true := by
  decide +kernel

theorem props13_3607 : (graphEndpointDecision (level13.getD 3607 dflt) && connCheck (level13.getD 3607 dflt) &&
    !graphPlanarDecision (level13.getD 3607 dflt)) = true := by
  decide +kernel

theorem props13_3608 : (graphEndpointDecision (level13.getD 3608 dflt) && connCheck (level13.getD 3608 dflt) &&
    !graphPlanarDecision (level13.getD 3608 dflt)) = true := by
  decide +kernel

theorem props13_3609 : (graphEndpointDecision (level13.getD 3609 dflt) && connCheck (level13.getD 3609 dflt) &&
    !graphPlanarDecision (level13.getD 3609 dflt)) = true := by
  decide +kernel

theorem props13_chunk360 : ∀ i ∈ List.range' 3600 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 3600 ∨ i = 3601 ∨ i = 3602 ∨ i = 3603 ∨ i = 3604 ∨ i = 3605 ∨ i = 3606 ∨ i = 3607 ∨ i = 3608 ∨ i = 3609 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_3600, props13_3601, props13_3602, props13_3603, props13_3604, props13_3605, props13_3606, props13_3607, props13_3608, props13_3609]

end SymPlGH.Paper.Census
