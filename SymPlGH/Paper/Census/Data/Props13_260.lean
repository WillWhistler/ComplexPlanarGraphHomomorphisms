module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_2600 : (graphEndpointDecision (level13.getD 2600 dflt) && connCheck (level13.getD 2600 dflt) &&
    !graphPlanarDecision (level13.getD 2600 dflt)) = true := by
  decide +kernel

theorem props13_2601 : (graphEndpointDecision (level13.getD 2601 dflt) && connCheck (level13.getD 2601 dflt) &&
    !graphPlanarDecision (level13.getD 2601 dflt)) = true := by
  decide +kernel

theorem props13_2602 : (graphEndpointDecision (level13.getD 2602 dflt) && connCheck (level13.getD 2602 dflt) &&
    !graphPlanarDecision (level13.getD 2602 dflt)) = true := by
  decide +kernel

theorem props13_2603 : (graphEndpointDecision (level13.getD 2603 dflt) && connCheck (level13.getD 2603 dflt) &&
    !graphPlanarDecision (level13.getD 2603 dflt)) = true := by
  decide +kernel

theorem props13_2604 : (graphEndpointDecision (level13.getD 2604 dflt) && connCheck (level13.getD 2604 dflt) &&
    !graphPlanarDecision (level13.getD 2604 dflt)) = true := by
  decide +kernel

theorem props13_2605 : (graphEndpointDecision (level13.getD 2605 dflt) && connCheck (level13.getD 2605 dflt) &&
    !graphPlanarDecision (level13.getD 2605 dflt)) = true := by
  decide +kernel

theorem props13_2606 : (graphEndpointDecision (level13.getD 2606 dflt) && connCheck (level13.getD 2606 dflt) &&
    !graphPlanarDecision (level13.getD 2606 dflt)) = true := by
  decide +kernel

theorem props13_2607 : (graphEndpointDecision (level13.getD 2607 dflt) && connCheck (level13.getD 2607 dflt) &&
    !graphPlanarDecision (level13.getD 2607 dflt)) = true := by
  decide +kernel

theorem props13_2608 : (graphEndpointDecision (level13.getD 2608 dflt) && connCheck (level13.getD 2608 dflt) &&
    !graphPlanarDecision (level13.getD 2608 dflt)) = true := by
  decide +kernel

theorem props13_2609 : (graphEndpointDecision (level13.getD 2609 dflt) && connCheck (level13.getD 2609 dflt) &&
    !graphPlanarDecision (level13.getD 2609 dflt)) = true := by
  decide +kernel

theorem props13_chunk260 : ∀ i ∈ List.range' 2600 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 2600 ∨ i = 2601 ∨ i = 2602 ∨ i = 2603 ∨ i = 2604 ∨ i = 2605 ∨ i = 2606 ∨ i = 2607 ∨ i = 2608 ∨ i = 2609 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_2600, props13_2601, props13_2602, props13_2603, props13_2604, props13_2605, props13_2606, props13_2607, props13_2608, props13_2609]

end SymPlGH.Paper.Census
