module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_3690 : (graphEndpointDecision (level13.getD 3690 dflt) && connCheck (level13.getD 3690 dflt) &&
    !graphPlanarDecision (level13.getD 3690 dflt)) = true := by
  decide +kernel

theorem props13_3691 : (graphEndpointDecision (level13.getD 3691 dflt) && connCheck (level13.getD 3691 dflt) &&
    !graphPlanarDecision (level13.getD 3691 dflt)) = true := by
  decide +kernel

theorem props13_3692 : (graphEndpointDecision (level13.getD 3692 dflt) && connCheck (level13.getD 3692 dflt) &&
    !graphPlanarDecision (level13.getD 3692 dflt)) = true := by
  decide +kernel

theorem props13_3693 : (graphEndpointDecision (level13.getD 3693 dflt) && connCheck (level13.getD 3693 dflt) &&
    !graphPlanarDecision (level13.getD 3693 dflt)) = true := by
  decide +kernel

theorem props13_3694 : (graphEndpointDecision (level13.getD 3694 dflt) && connCheck (level13.getD 3694 dflt) &&
    !graphPlanarDecision (level13.getD 3694 dflt)) = true := by
  decide +kernel

theorem props13_3695 : (graphEndpointDecision (level13.getD 3695 dflt) && connCheck (level13.getD 3695 dflt) &&
    !graphPlanarDecision (level13.getD 3695 dflt)) = true := by
  decide +kernel

theorem props13_3696 : (graphEndpointDecision (level13.getD 3696 dflt) && connCheck (level13.getD 3696 dflt) &&
    !graphPlanarDecision (level13.getD 3696 dflt)) = true := by
  decide +kernel

theorem props13_3697 : (graphEndpointDecision (level13.getD 3697 dflt) && connCheck (level13.getD 3697 dflt) &&
    !graphPlanarDecision (level13.getD 3697 dflt)) = true := by
  decide +kernel

theorem props13_3698 : (graphEndpointDecision (level13.getD 3698 dflt) && connCheck (level13.getD 3698 dflt) &&
    !graphPlanarDecision (level13.getD 3698 dflt)) = true := by
  decide +kernel

theorem props13_3699 : (graphEndpointDecision (level13.getD 3699 dflt) && connCheck (level13.getD 3699 dflt) &&
    !graphPlanarDecision (level13.getD 3699 dflt)) = true := by
  decide +kernel

theorem props13_chunk369 : ∀ i ∈ List.range' 3690 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 3690 ∨ i = 3691 ∨ i = 3692 ∨ i = 3693 ∨ i = 3694 ∨ i = 3695 ∨ i = 3696 ∨ i = 3697 ∨ i = 3698 ∨ i = 3699 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_3690, props13_3691, props13_3692, props13_3693, props13_3694, props13_3695, props13_3696, props13_3697, props13_3698, props13_3699]

end SymPlGH.Paper.Census
