module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_2810 : (graphEndpointDecision (level13.getD 2810 dflt) && connCheck (level13.getD 2810 dflt) &&
    !graphPlanarDecision (level13.getD 2810 dflt)) = true := by
  decide +kernel

theorem props13_2811 : (graphEndpointDecision (level13.getD 2811 dflt) && connCheck (level13.getD 2811 dflt) &&
    !graphPlanarDecision (level13.getD 2811 dflt)) = true := by
  decide +kernel

theorem props13_2812 : (graphEndpointDecision (level13.getD 2812 dflt) && connCheck (level13.getD 2812 dflt) &&
    !graphPlanarDecision (level13.getD 2812 dflt)) = true := by
  decide +kernel

theorem props13_2813 : (graphEndpointDecision (level13.getD 2813 dflt) && connCheck (level13.getD 2813 dflt) &&
    !graphPlanarDecision (level13.getD 2813 dflt)) = true := by
  decide +kernel

theorem props13_2814 : (graphEndpointDecision (level13.getD 2814 dflt) && connCheck (level13.getD 2814 dflt) &&
    !graphPlanarDecision (level13.getD 2814 dflt)) = true := by
  decide +kernel

theorem props13_2815 : (graphEndpointDecision (level13.getD 2815 dflt) && connCheck (level13.getD 2815 dflt) &&
    !graphPlanarDecision (level13.getD 2815 dflt)) = true := by
  decide +kernel

theorem props13_2816 : (graphEndpointDecision (level13.getD 2816 dflt) && connCheck (level13.getD 2816 dflt) &&
    !graphPlanarDecision (level13.getD 2816 dflt)) = true := by
  decide +kernel

theorem props13_2817 : (graphEndpointDecision (level13.getD 2817 dflt) && connCheck (level13.getD 2817 dflt) &&
    !graphPlanarDecision (level13.getD 2817 dflt)) = true := by
  decide +kernel

theorem props13_2818 : (graphEndpointDecision (level13.getD 2818 dflt) && connCheck (level13.getD 2818 dflt) &&
    !graphPlanarDecision (level13.getD 2818 dflt)) = true := by
  decide +kernel

theorem props13_2819 : (graphEndpointDecision (level13.getD 2819 dflt) && connCheck (level13.getD 2819 dflt) &&
    !graphPlanarDecision (level13.getD 2819 dflt)) = true := by
  decide +kernel

theorem props13_chunk281 : ∀ i ∈ List.range' 2810 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 2810 ∨ i = 2811 ∨ i = 2812 ∨ i = 2813 ∨ i = 2814 ∨ i = 2815 ∨ i = 2816 ∨ i = 2817 ∨ i = 2818 ∨ i = 2819 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_2810, props13_2811, props13_2812, props13_2813, props13_2814, props13_2815, props13_2816, props13_2817, props13_2818, props13_2819]

end SymPlGH.Paper.Census
