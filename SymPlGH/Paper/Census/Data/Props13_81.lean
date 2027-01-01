module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_810 : (graphEndpointDecision (level13.getD 810 dflt) && connCheck (level13.getD 810 dflt) &&
    !graphPlanarDecision (level13.getD 810 dflt)) = true := by
  decide +kernel

theorem props13_811 : (graphEndpointDecision (level13.getD 811 dflt) && connCheck (level13.getD 811 dflt) &&
    !graphPlanarDecision (level13.getD 811 dflt)) = true := by
  decide +kernel

theorem props13_812 : (graphEndpointDecision (level13.getD 812 dflt) && connCheck (level13.getD 812 dflt) &&
    !graphPlanarDecision (level13.getD 812 dflt)) = true := by
  decide +kernel

theorem props13_813 : (graphEndpointDecision (level13.getD 813 dflt) && connCheck (level13.getD 813 dflt) &&
    !graphPlanarDecision (level13.getD 813 dflt)) = true := by
  decide +kernel

theorem props13_814 : (graphEndpointDecision (level13.getD 814 dflt) && connCheck (level13.getD 814 dflt) &&
    !graphPlanarDecision (level13.getD 814 dflt)) = true := by
  decide +kernel

theorem props13_815 : (graphEndpointDecision (level13.getD 815 dflt) && connCheck (level13.getD 815 dflt) &&
    !graphPlanarDecision (level13.getD 815 dflt)) = true := by
  decide +kernel

theorem props13_816 : (graphEndpointDecision (level13.getD 816 dflt) && connCheck (level13.getD 816 dflt) &&
    !graphPlanarDecision (level13.getD 816 dflt)) = true := by
  decide +kernel

theorem props13_817 : (graphEndpointDecision (level13.getD 817 dflt) && connCheck (level13.getD 817 dflt) &&
    !graphPlanarDecision (level13.getD 817 dflt)) = true := by
  decide +kernel

theorem props13_818 : (graphEndpointDecision (level13.getD 818 dflt) && connCheck (level13.getD 818 dflt) &&
    !graphPlanarDecision (level13.getD 818 dflt)) = true := by
  decide +kernel

theorem props13_819 : (graphEndpointDecision (level13.getD 819 dflt) && connCheck (level13.getD 819 dflt) &&
    !graphPlanarDecision (level13.getD 819 dflt)) = true := by
  decide +kernel

theorem props13_chunk81 : ∀ i ∈ List.range' 810 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 810 ∨ i = 811 ∨ i = 812 ∨ i = 813 ∨ i = 814 ∨ i = 815 ∨ i = 816 ∨ i = 817 ∨ i = 818 ∨ i = 819 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_810, props13_811, props13_812, props13_813, props13_814, props13_815, props13_816, props13_817, props13_818, props13_819]

end SymPlGH.Paper.Census
