module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_2850 : (graphEndpointDecision (level13.getD 2850 dflt) && connCheck (level13.getD 2850 dflt) &&
    !graphPlanarDecision (level13.getD 2850 dflt)) = true := by
  decide +kernel

theorem props13_2851 : (graphEndpointDecision (level13.getD 2851 dflt) && connCheck (level13.getD 2851 dflt) &&
    !graphPlanarDecision (level13.getD 2851 dflt)) = true := by
  decide +kernel

theorem props13_2852 : (graphEndpointDecision (level13.getD 2852 dflt) && connCheck (level13.getD 2852 dflt) &&
    !graphPlanarDecision (level13.getD 2852 dflt)) = true := by
  decide +kernel

theorem props13_2853 : (graphEndpointDecision (level13.getD 2853 dflt) && connCheck (level13.getD 2853 dflt) &&
    !graphPlanarDecision (level13.getD 2853 dflt)) = true := by
  decide +kernel

theorem props13_2854 : (graphEndpointDecision (level13.getD 2854 dflt) && connCheck (level13.getD 2854 dflt) &&
    !graphPlanarDecision (level13.getD 2854 dflt)) = true := by
  decide +kernel

theorem props13_2855 : (graphEndpointDecision (level13.getD 2855 dflt) && connCheck (level13.getD 2855 dflt) &&
    !graphPlanarDecision (level13.getD 2855 dflt)) = true := by
  decide +kernel

theorem props13_2856 : (graphEndpointDecision (level13.getD 2856 dflt) && connCheck (level13.getD 2856 dflt) &&
    !graphPlanarDecision (level13.getD 2856 dflt)) = true := by
  decide +kernel

theorem props13_2857 : (graphEndpointDecision (level13.getD 2857 dflt) && connCheck (level13.getD 2857 dflt) &&
    !graphPlanarDecision (level13.getD 2857 dflt)) = true := by
  decide +kernel

theorem props13_2858 : (graphEndpointDecision (level13.getD 2858 dflt) && connCheck (level13.getD 2858 dflt) &&
    !graphPlanarDecision (level13.getD 2858 dflt)) = true := by
  decide +kernel

theorem props13_2859 : (graphEndpointDecision (level13.getD 2859 dflt) && connCheck (level13.getD 2859 dflt) &&
    !graphPlanarDecision (level13.getD 2859 dflt)) = true := by
  decide +kernel

theorem props13_chunk285 : ∀ i ∈ List.range' 2850 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 2850 ∨ i = 2851 ∨ i = 2852 ∨ i = 2853 ∨ i = 2854 ∨ i = 2855 ∨ i = 2856 ∨ i = 2857 ∨ i = 2858 ∨ i = 2859 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_2850, props13_2851, props13_2852, props13_2853, props13_2854, props13_2855, props13_2856, props13_2857, props13_2858, props13_2859]

end SymPlGH.Paper.Census
