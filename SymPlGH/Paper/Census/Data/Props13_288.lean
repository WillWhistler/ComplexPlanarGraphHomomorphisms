module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_2880 : (graphEndpointDecision (level13.getD 2880 dflt) && connCheck (level13.getD 2880 dflt) &&
    !graphPlanarDecision (level13.getD 2880 dflt)) = true := by
  decide +kernel

theorem props13_2881 : (graphEndpointDecision (level13.getD 2881 dflt) && connCheck (level13.getD 2881 dflt) &&
    !graphPlanarDecision (level13.getD 2881 dflt)) = true := by
  decide +kernel

theorem props13_2882 : (graphEndpointDecision (level13.getD 2882 dflt) && connCheck (level13.getD 2882 dflt) &&
    !graphPlanarDecision (level13.getD 2882 dflt)) = true := by
  decide +kernel

theorem props13_2883 : (graphEndpointDecision (level13.getD 2883 dflt) && connCheck (level13.getD 2883 dflt) &&
    !graphPlanarDecision (level13.getD 2883 dflt)) = true := by
  decide +kernel

theorem props13_2884 : (graphEndpointDecision (level13.getD 2884 dflt) && connCheck (level13.getD 2884 dflt) &&
    !graphPlanarDecision (level13.getD 2884 dflt)) = true := by
  decide +kernel

theorem props13_2885 : (graphEndpointDecision (level13.getD 2885 dflt) && connCheck (level13.getD 2885 dflt) &&
    !graphPlanarDecision (level13.getD 2885 dflt)) = true := by
  decide +kernel

theorem props13_2886 : (graphEndpointDecision (level13.getD 2886 dflt) && connCheck (level13.getD 2886 dflt) &&
    !graphPlanarDecision (level13.getD 2886 dflt)) = true := by
  decide +kernel

theorem props13_2887 : (graphEndpointDecision (level13.getD 2887 dflt) && connCheck (level13.getD 2887 dflt) &&
    !graphPlanarDecision (level13.getD 2887 dflt)) = true := by
  decide +kernel

theorem props13_2888 : (graphEndpointDecision (level13.getD 2888 dflt) && connCheck (level13.getD 2888 dflt) &&
    !graphPlanarDecision (level13.getD 2888 dflt)) = true := by
  decide +kernel

theorem props13_2889 : (graphEndpointDecision (level13.getD 2889 dflt) && connCheck (level13.getD 2889 dflt) &&
    !graphPlanarDecision (level13.getD 2889 dflt)) = true := by
  decide +kernel

theorem props13_chunk288 : ∀ i ∈ List.range' 2880 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 2880 ∨ i = 2881 ∨ i = 2882 ∨ i = 2883 ∨ i = 2884 ∨ i = 2885 ∨ i = 2886 ∨ i = 2887 ∨ i = 2888 ∨ i = 2889 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_2880, props13_2881, props13_2882, props13_2883, props13_2884, props13_2885, props13_2886, props13_2887, props13_2888, props13_2889]

end SymPlGH.Paper.Census
