module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_920 : (graphEndpointDecision (level13.getD 920 dflt) && connCheck (level13.getD 920 dflt) &&
    !graphPlanarDecision (level13.getD 920 dflt)) = true := by
  decide +kernel

theorem props13_921 : (graphEndpointDecision (level13.getD 921 dflt) && connCheck (level13.getD 921 dflt) &&
    !graphPlanarDecision (level13.getD 921 dflt)) = true := by
  decide +kernel

theorem props13_922 : (graphEndpointDecision (level13.getD 922 dflt) && connCheck (level13.getD 922 dflt) &&
    !graphPlanarDecision (level13.getD 922 dflt)) = true := by
  decide +kernel

theorem props13_923 : (graphEndpointDecision (level13.getD 923 dflt) && connCheck (level13.getD 923 dflt) &&
    !graphPlanarDecision (level13.getD 923 dflt)) = true := by
  decide +kernel

theorem props13_924 : (graphEndpointDecision (level13.getD 924 dflt) && connCheck (level13.getD 924 dflt) &&
    !graphPlanarDecision (level13.getD 924 dflt)) = true := by
  decide +kernel

theorem props13_925 : (graphEndpointDecision (level13.getD 925 dflt) && connCheck (level13.getD 925 dflt) &&
    !graphPlanarDecision (level13.getD 925 dflt)) = true := by
  decide +kernel

theorem props13_926 : (graphEndpointDecision (level13.getD 926 dflt) && connCheck (level13.getD 926 dflt) &&
    !graphPlanarDecision (level13.getD 926 dflt)) = true := by
  decide +kernel

theorem props13_927 : (graphEndpointDecision (level13.getD 927 dflt) && connCheck (level13.getD 927 dflt) &&
    !graphPlanarDecision (level13.getD 927 dflt)) = true := by
  decide +kernel

theorem props13_928 : (graphEndpointDecision (level13.getD 928 dflt) && connCheck (level13.getD 928 dflt) &&
    !graphPlanarDecision (level13.getD 928 dflt)) = true := by
  decide +kernel

theorem props13_929 : (graphEndpointDecision (level13.getD 929 dflt) && connCheck (level13.getD 929 dflt) &&
    !graphPlanarDecision (level13.getD 929 dflt)) = true := by
  decide +kernel

theorem props13_chunk92 : ∀ i ∈ List.range' 920 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 920 ∨ i = 921 ∨ i = 922 ∨ i = 923 ∨ i = 924 ∨ i = 925 ∨ i = 926 ∨ i = 927 ∨ i = 928 ∨ i = 929 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_920, props13_921, props13_922, props13_923, props13_924, props13_925, props13_926, props13_927, props13_928, props13_929]

end SymPlGH.Paper.Census
