module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_2930 : (graphEndpointDecision (level13.getD 2930 dflt) && connCheck (level13.getD 2930 dflt) &&
    !graphPlanarDecision (level13.getD 2930 dflt)) = true := by
  decide +kernel

theorem props13_2931 : (graphEndpointDecision (level13.getD 2931 dflt) && connCheck (level13.getD 2931 dflt) &&
    !graphPlanarDecision (level13.getD 2931 dflt)) = true := by
  decide +kernel

theorem props13_2932 : (graphEndpointDecision (level13.getD 2932 dflt) && connCheck (level13.getD 2932 dflt) &&
    !graphPlanarDecision (level13.getD 2932 dflt)) = true := by
  decide +kernel

theorem props13_2933 : (graphEndpointDecision (level13.getD 2933 dflt) && connCheck (level13.getD 2933 dflt) &&
    !graphPlanarDecision (level13.getD 2933 dflt)) = true := by
  decide +kernel

theorem props13_2934 : (graphEndpointDecision (level13.getD 2934 dflt) && connCheck (level13.getD 2934 dflt) &&
    !graphPlanarDecision (level13.getD 2934 dflt)) = true := by
  decide +kernel

theorem props13_2935 : (graphEndpointDecision (level13.getD 2935 dflt) && connCheck (level13.getD 2935 dflt) &&
    !graphPlanarDecision (level13.getD 2935 dflt)) = true := by
  decide +kernel

theorem props13_2936 : (graphEndpointDecision (level13.getD 2936 dflt) && connCheck (level13.getD 2936 dflt) &&
    !graphPlanarDecision (level13.getD 2936 dflt)) = true := by
  decide +kernel

theorem props13_2937 : (graphEndpointDecision (level13.getD 2937 dflt) && connCheck (level13.getD 2937 dflt) &&
    !graphPlanarDecision (level13.getD 2937 dflt)) = true := by
  decide +kernel

theorem props13_2938 : (graphEndpointDecision (level13.getD 2938 dflt) && connCheck (level13.getD 2938 dflt) &&
    !graphPlanarDecision (level13.getD 2938 dflt)) = true := by
  decide +kernel

theorem props13_2939 : (graphEndpointDecision (level13.getD 2939 dflt) && connCheck (level13.getD 2939 dflt) &&
    !graphPlanarDecision (level13.getD 2939 dflt)) = true := by
  decide +kernel

theorem props13_chunk293 : ∀ i ∈ List.range' 2930 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 2930 ∨ i = 2931 ∨ i = 2932 ∨ i = 2933 ∨ i = 2934 ∨ i = 2935 ∨ i = 2936 ∨ i = 2937 ∨ i = 2938 ∨ i = 2939 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_2930, props13_2931, props13_2932, props13_2933, props13_2934, props13_2935, props13_2936, props13_2937, props13_2938, props13_2939]

end SymPlGH.Paper.Census
