module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_2780 : (graphEndpointDecision (level13.getD 2780 dflt) && connCheck (level13.getD 2780 dflt) &&
    !graphPlanarDecision (level13.getD 2780 dflt)) = true := by
  decide +kernel

theorem props13_2781 : (graphEndpointDecision (level13.getD 2781 dflt) && connCheck (level13.getD 2781 dflt) &&
    !graphPlanarDecision (level13.getD 2781 dflt)) = true := by
  decide +kernel

theorem props13_2782 : (graphEndpointDecision (level13.getD 2782 dflt) && connCheck (level13.getD 2782 dflt) &&
    !graphPlanarDecision (level13.getD 2782 dflt)) = true := by
  decide +kernel

theorem props13_2783 : (graphEndpointDecision (level13.getD 2783 dflt) && connCheck (level13.getD 2783 dflt) &&
    !graphPlanarDecision (level13.getD 2783 dflt)) = true := by
  decide +kernel

theorem props13_2784 : (graphEndpointDecision (level13.getD 2784 dflt) && connCheck (level13.getD 2784 dflt) &&
    !graphPlanarDecision (level13.getD 2784 dflt)) = true := by
  decide +kernel

theorem props13_2785 : (graphEndpointDecision (level13.getD 2785 dflt) && connCheck (level13.getD 2785 dflt) &&
    !graphPlanarDecision (level13.getD 2785 dflt)) = true := by
  decide +kernel

theorem props13_2786 : (graphEndpointDecision (level13.getD 2786 dflt) && connCheck (level13.getD 2786 dflt) &&
    !graphPlanarDecision (level13.getD 2786 dflt)) = true := by
  decide +kernel

theorem props13_2787 : (graphEndpointDecision (level13.getD 2787 dflt) && connCheck (level13.getD 2787 dflt) &&
    !graphPlanarDecision (level13.getD 2787 dflt)) = true := by
  decide +kernel

theorem props13_2788 : (graphEndpointDecision (level13.getD 2788 dflt) && connCheck (level13.getD 2788 dflt) &&
    !graphPlanarDecision (level13.getD 2788 dflt)) = true := by
  decide +kernel

theorem props13_2789 : (graphEndpointDecision (level13.getD 2789 dflt) && connCheck (level13.getD 2789 dflt) &&
    !graphPlanarDecision (level13.getD 2789 dflt)) = true := by
  decide +kernel

theorem props13_chunk278 : ∀ i ∈ List.range' 2780 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 2780 ∨ i = 2781 ∨ i = 2782 ∨ i = 2783 ∨ i = 2784 ∨ i = 2785 ∨ i = 2786 ∨ i = 2787 ∨ i = 2788 ∨ i = 2789 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_2780, props13_2781, props13_2782, props13_2783, props13_2784, props13_2785, props13_2786, props13_2787, props13_2788, props13_2789]

end SymPlGH.Paper.Census
