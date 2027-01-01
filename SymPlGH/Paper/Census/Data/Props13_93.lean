module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_930 : (graphEndpointDecision (level13.getD 930 dflt) && connCheck (level13.getD 930 dflt) &&
    !graphPlanarDecision (level13.getD 930 dflt)) = true := by
  decide +kernel

theorem props13_931 : (graphEndpointDecision (level13.getD 931 dflt) && connCheck (level13.getD 931 dflt) &&
    !graphPlanarDecision (level13.getD 931 dflt)) = true := by
  decide +kernel

theorem props13_932 : (graphEndpointDecision (level13.getD 932 dflt) && connCheck (level13.getD 932 dflt) &&
    !graphPlanarDecision (level13.getD 932 dflt)) = true := by
  decide +kernel

theorem props13_933 : (graphEndpointDecision (level13.getD 933 dflt) && connCheck (level13.getD 933 dflt) &&
    !graphPlanarDecision (level13.getD 933 dflt)) = true := by
  decide +kernel

theorem props13_934 : (graphEndpointDecision (level13.getD 934 dflt) && connCheck (level13.getD 934 dflt) &&
    !graphPlanarDecision (level13.getD 934 dflt)) = true := by
  decide +kernel

theorem props13_935 : (graphEndpointDecision (level13.getD 935 dflt) && connCheck (level13.getD 935 dflt) &&
    !graphPlanarDecision (level13.getD 935 dflt)) = true := by
  decide +kernel

theorem props13_936 : (graphEndpointDecision (level13.getD 936 dflt) && connCheck (level13.getD 936 dflt) &&
    !graphPlanarDecision (level13.getD 936 dflt)) = true := by
  decide +kernel

theorem props13_937 : (graphEndpointDecision (level13.getD 937 dflt) && connCheck (level13.getD 937 dflt) &&
    !graphPlanarDecision (level13.getD 937 dflt)) = true := by
  decide +kernel

theorem props13_938 : (graphEndpointDecision (level13.getD 938 dflt) && connCheck (level13.getD 938 dflt) &&
    !graphPlanarDecision (level13.getD 938 dflt)) = true := by
  decide +kernel

theorem props13_939 : (graphEndpointDecision (level13.getD 939 dflt) && connCheck (level13.getD 939 dflt) &&
    !graphPlanarDecision (level13.getD 939 dflt)) = true := by
  decide +kernel

theorem props13_chunk93 : ∀ i ∈ List.range' 930 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 930 ∨ i = 931 ∨ i = 932 ∨ i = 933 ∨ i = 934 ∨ i = 935 ∨ i = 936 ∨ i = 937 ∨ i = 938 ∨ i = 939 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_930, props13_931, props13_932, props13_933, props13_934, props13_935, props13_936, props13_937, props13_938, props13_939]

end SymPlGH.Paper.Census
