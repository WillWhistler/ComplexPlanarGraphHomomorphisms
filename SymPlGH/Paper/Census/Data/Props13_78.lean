module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_780 : (graphEndpointDecision (level13.getD 780 dflt) && connCheck (level13.getD 780 dflt) &&
    !graphPlanarDecision (level13.getD 780 dflt)) = true := by
  decide +kernel

theorem props13_781 : (graphEndpointDecision (level13.getD 781 dflt) && connCheck (level13.getD 781 dflt) &&
    !graphPlanarDecision (level13.getD 781 dflt)) = true := by
  decide +kernel

theorem props13_782 : (graphEndpointDecision (level13.getD 782 dflt) && connCheck (level13.getD 782 dflt) &&
    !graphPlanarDecision (level13.getD 782 dflt)) = true := by
  decide +kernel

theorem props13_783 : (graphEndpointDecision (level13.getD 783 dflt) && connCheck (level13.getD 783 dflt) &&
    !graphPlanarDecision (level13.getD 783 dflt)) = true := by
  decide +kernel

theorem props13_784 : (graphEndpointDecision (level13.getD 784 dflt) && connCheck (level13.getD 784 dflt) &&
    !graphPlanarDecision (level13.getD 784 dflt)) = true := by
  decide +kernel

theorem props13_785 : (graphEndpointDecision (level13.getD 785 dflt) && connCheck (level13.getD 785 dflt) &&
    !graphPlanarDecision (level13.getD 785 dflt)) = true := by
  decide +kernel

theorem props13_786 : (graphEndpointDecision (level13.getD 786 dflt) && connCheck (level13.getD 786 dflt) &&
    !graphPlanarDecision (level13.getD 786 dflt)) = true := by
  decide +kernel

theorem props13_787 : (graphEndpointDecision (level13.getD 787 dflt) && connCheck (level13.getD 787 dflt) &&
    !graphPlanarDecision (level13.getD 787 dflt)) = true := by
  decide +kernel

theorem props13_788 : (graphEndpointDecision (level13.getD 788 dflt) && connCheck (level13.getD 788 dflt) &&
    !graphPlanarDecision (level13.getD 788 dflt)) = true := by
  decide +kernel

theorem props13_789 : (graphEndpointDecision (level13.getD 789 dflt) && connCheck (level13.getD 789 dflt) &&
    !graphPlanarDecision (level13.getD 789 dflt)) = true := by
  decide +kernel

theorem props13_chunk78 : ∀ i ∈ List.range' 780 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 780 ∨ i = 781 ∨ i = 782 ∨ i = 783 ∨ i = 784 ∨ i = 785 ∨ i = 786 ∨ i = 787 ∨ i = 788 ∨ i = 789 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_780, props13_781, props13_782, props13_783, props13_784, props13_785, props13_786, props13_787, props13_788, props13_789]

end SymPlGH.Paper.Census
