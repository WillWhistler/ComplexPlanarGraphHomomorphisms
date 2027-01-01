module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_690 : (graphEndpointDecision (level13.getD 690 dflt) && connCheck (level13.getD 690 dflt) &&
    !graphPlanarDecision (level13.getD 690 dflt)) = true := by
  decide +kernel

theorem props13_691 : (graphEndpointDecision (level13.getD 691 dflt) && connCheck (level13.getD 691 dflt) &&
    !graphPlanarDecision (level13.getD 691 dflt)) = true := by
  decide +kernel

theorem props13_692 : (graphEndpointDecision (level13.getD 692 dflt) && connCheck (level13.getD 692 dflt) &&
    !graphPlanarDecision (level13.getD 692 dflt)) = true := by
  decide +kernel

theorem props13_693 : (graphEndpointDecision (level13.getD 693 dflt) && connCheck (level13.getD 693 dflt) &&
    !graphPlanarDecision (level13.getD 693 dflt)) = true := by
  decide +kernel

theorem props13_694 : (graphEndpointDecision (level13.getD 694 dflt) && connCheck (level13.getD 694 dflt) &&
    !graphPlanarDecision (level13.getD 694 dflt)) = true := by
  decide +kernel

theorem props13_695 : (graphEndpointDecision (level13.getD 695 dflt) && connCheck (level13.getD 695 dflt) &&
    !graphPlanarDecision (level13.getD 695 dflt)) = true := by
  decide +kernel

theorem props13_696 : (graphEndpointDecision (level13.getD 696 dflt) && connCheck (level13.getD 696 dflt) &&
    !graphPlanarDecision (level13.getD 696 dflt)) = true := by
  decide +kernel

theorem props13_697 : (graphEndpointDecision (level13.getD 697 dflt) && connCheck (level13.getD 697 dflt) &&
    !graphPlanarDecision (level13.getD 697 dflt)) = true := by
  decide +kernel

theorem props13_698 : (graphEndpointDecision (level13.getD 698 dflt) && connCheck (level13.getD 698 dflt) &&
    !graphPlanarDecision (level13.getD 698 dflt)) = true := by
  decide +kernel

theorem props13_699 : (graphEndpointDecision (level13.getD 699 dflt) && connCheck (level13.getD 699 dflt) &&
    !graphPlanarDecision (level13.getD 699 dflt)) = true := by
  decide +kernel

theorem props13_chunk69 : ∀ i ∈ List.range' 690 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 690 ∨ i = 691 ∨ i = 692 ∨ i = 693 ∨ i = 694 ∨ i = 695 ∨ i = 696 ∨ i = 697 ∨ i = 698 ∨ i = 699 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_690, props13_691, props13_692, props13_693, props13_694, props13_695, props13_696, props13_697, props13_698, props13_699]

end SymPlGH.Paper.Census
