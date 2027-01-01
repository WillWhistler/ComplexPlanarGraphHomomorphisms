module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_3780 : (graphEndpointDecision (level13.getD 3780 dflt) && connCheck (level13.getD 3780 dflt) &&
    !graphPlanarDecision (level13.getD 3780 dflt)) = true := by
  decide +kernel

theorem props13_3781 : (graphEndpointDecision (level13.getD 3781 dflt) && connCheck (level13.getD 3781 dflt) &&
    !graphPlanarDecision (level13.getD 3781 dflt)) = true := by
  decide +kernel

theorem props13_3782 : (graphEndpointDecision (level13.getD 3782 dflt) && connCheck (level13.getD 3782 dflt) &&
    !graphPlanarDecision (level13.getD 3782 dflt)) = true := by
  decide +kernel

theorem props13_3783 : (graphEndpointDecision (level13.getD 3783 dflt) && connCheck (level13.getD 3783 dflt) &&
    !graphPlanarDecision (level13.getD 3783 dflt)) = true := by
  decide +kernel

theorem props13_3784 : (graphEndpointDecision (level13.getD 3784 dflt) && connCheck (level13.getD 3784 dflt) &&
    !graphPlanarDecision (level13.getD 3784 dflt)) = true := by
  decide +kernel

theorem props13_3785 : (graphEndpointDecision (level13.getD 3785 dflt) && connCheck (level13.getD 3785 dflt) &&
    !graphPlanarDecision (level13.getD 3785 dflt)) = true := by
  decide +kernel

theorem props13_3786 : (graphEndpointDecision (level13.getD 3786 dflt) && connCheck (level13.getD 3786 dflt) &&
    !graphPlanarDecision (level13.getD 3786 dflt)) = true := by
  decide +kernel

theorem props13_3787 : (graphEndpointDecision (level13.getD 3787 dflt) && connCheck (level13.getD 3787 dflt) &&
    !graphPlanarDecision (level13.getD 3787 dflt)) = true := by
  decide +kernel

theorem props13_3788 : (graphEndpointDecision (level13.getD 3788 dflt) && connCheck (level13.getD 3788 dflt) &&
    !graphPlanarDecision (level13.getD 3788 dflt)) = true := by
  decide +kernel

theorem props13_3789 : (graphEndpointDecision (level13.getD 3789 dflt) && connCheck (level13.getD 3789 dflt) &&
    !graphPlanarDecision (level13.getD 3789 dflt)) = true := by
  decide +kernel

theorem props13_chunk378 : ∀ i ∈ List.range' 3780 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 3780 ∨ i = 3781 ∨ i = 3782 ∨ i = 3783 ∨ i = 3784 ∨ i = 3785 ∨ i = 3786 ∨ i = 3787 ∨ i = 3788 ∨ i = 3789 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_3780, props13_3781, props13_3782, props13_3783, props13_3784, props13_3785, props13_3786, props13_3787, props13_3788, props13_3789]

end SymPlGH.Paper.Census
