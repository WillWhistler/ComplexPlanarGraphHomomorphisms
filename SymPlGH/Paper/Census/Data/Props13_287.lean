module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_2870 : (graphEndpointDecision (level13.getD 2870 dflt) && connCheck (level13.getD 2870 dflt) &&
    !graphPlanarDecision (level13.getD 2870 dflt)) = true := by
  decide +kernel

theorem props13_2871 : (graphEndpointDecision (level13.getD 2871 dflt) && connCheck (level13.getD 2871 dflt) &&
    !graphPlanarDecision (level13.getD 2871 dflt)) = true := by
  decide +kernel

theorem props13_2872 : (graphEndpointDecision (level13.getD 2872 dflt) && connCheck (level13.getD 2872 dflt) &&
    !graphPlanarDecision (level13.getD 2872 dflt)) = true := by
  decide +kernel

theorem props13_2873 : (graphEndpointDecision (level13.getD 2873 dflt) && connCheck (level13.getD 2873 dflt) &&
    !graphPlanarDecision (level13.getD 2873 dflt)) = true := by
  decide +kernel

theorem props13_2874 : (graphEndpointDecision (level13.getD 2874 dflt) && connCheck (level13.getD 2874 dflt) &&
    !graphPlanarDecision (level13.getD 2874 dflt)) = true := by
  decide +kernel

theorem props13_2875 : (graphEndpointDecision (level13.getD 2875 dflt) && connCheck (level13.getD 2875 dflt) &&
    !graphPlanarDecision (level13.getD 2875 dflt)) = true := by
  decide +kernel

theorem props13_2876 : (graphEndpointDecision (level13.getD 2876 dflt) && connCheck (level13.getD 2876 dflt) &&
    !graphPlanarDecision (level13.getD 2876 dflt)) = true := by
  decide +kernel

theorem props13_2877 : (graphEndpointDecision (level13.getD 2877 dflt) && connCheck (level13.getD 2877 dflt) &&
    !graphPlanarDecision (level13.getD 2877 dflt)) = true := by
  decide +kernel

theorem props13_2878 : (graphEndpointDecision (level13.getD 2878 dflt) && connCheck (level13.getD 2878 dflt) &&
    !graphPlanarDecision (level13.getD 2878 dflt)) = true := by
  decide +kernel

theorem props13_2879 : (graphEndpointDecision (level13.getD 2879 dflt) && connCheck (level13.getD 2879 dflt) &&
    !graphPlanarDecision (level13.getD 2879 dflt)) = true := by
  decide +kernel

theorem props13_chunk287 : ∀ i ∈ List.range' 2870 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 2870 ∨ i = 2871 ∨ i = 2872 ∨ i = 2873 ∨ i = 2874 ∨ i = 2875 ∨ i = 2876 ∨ i = 2877 ∨ i = 2878 ∨ i = 2879 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_2870, props13_2871, props13_2872, props13_2873, props13_2874, props13_2875, props13_2876, props13_2877, props13_2878, props13_2879]

end SymPlGH.Paper.Census
