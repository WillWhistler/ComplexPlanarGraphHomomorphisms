module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_3930 : (graphEndpointDecision (level13.getD 3930 dflt) && connCheck (level13.getD 3930 dflt) &&
    !graphPlanarDecision (level13.getD 3930 dflt)) = true := by
  decide +kernel

theorem props13_3931 : (graphEndpointDecision (level13.getD 3931 dflt) && connCheck (level13.getD 3931 dflt) &&
    !graphPlanarDecision (level13.getD 3931 dflt)) = true := by
  decide +kernel

theorem props13_3932 : (graphEndpointDecision (level13.getD 3932 dflt) && connCheck (level13.getD 3932 dflt) &&
    !graphPlanarDecision (level13.getD 3932 dflt)) = true := by
  decide +kernel

theorem props13_3933 : (graphEndpointDecision (level13.getD 3933 dflt) && connCheck (level13.getD 3933 dflt) &&
    !graphPlanarDecision (level13.getD 3933 dflt)) = true := by
  decide +kernel

theorem props13_3934 : (graphEndpointDecision (level13.getD 3934 dflt) && connCheck (level13.getD 3934 dflt) &&
    !graphPlanarDecision (level13.getD 3934 dflt)) = true := by
  decide +kernel

theorem props13_3935 : (graphEndpointDecision (level13.getD 3935 dflt) && connCheck (level13.getD 3935 dflt) &&
    !graphPlanarDecision (level13.getD 3935 dflt)) = true := by
  decide +kernel

theorem props13_3936 : (graphEndpointDecision (level13.getD 3936 dflt) && connCheck (level13.getD 3936 dflt) &&
    !graphPlanarDecision (level13.getD 3936 dflt)) = true := by
  decide +kernel

theorem props13_3937 : (graphEndpointDecision (level13.getD 3937 dflt) && connCheck (level13.getD 3937 dflt) &&
    !graphPlanarDecision (level13.getD 3937 dflt)) = true := by
  decide +kernel

theorem props13_3938 : (graphEndpointDecision (level13.getD 3938 dflt) && connCheck (level13.getD 3938 dflt) &&
    !graphPlanarDecision (level13.getD 3938 dflt)) = true := by
  decide +kernel

theorem props13_3939 : (graphEndpointDecision (level13.getD 3939 dflt) && connCheck (level13.getD 3939 dflt) &&
    !graphPlanarDecision (level13.getD 3939 dflt)) = true := by
  decide +kernel

theorem props13_chunk393 : ∀ i ∈ List.range' 3930 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 3930 ∨ i = 3931 ∨ i = 3932 ∨ i = 3933 ∨ i = 3934 ∨ i = 3935 ∨ i = 3936 ∨ i = 3937 ∨ i = 3938 ∨ i = 3939 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_3930, props13_3931, props13_3932, props13_3933, props13_3934, props13_3935, props13_3936, props13_3937, props13_3938, props13_3939]

end SymPlGH.Paper.Census
