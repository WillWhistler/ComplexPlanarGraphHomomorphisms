module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_10 : (graphEndpointDecision (level13.getD 10 dflt) && connCheck (level13.getD 10 dflt) &&
    !graphPlanarDecision (level13.getD 10 dflt)) = true := by
  decide +kernel

theorem props13_11 : (graphEndpointDecision (level13.getD 11 dflt) && connCheck (level13.getD 11 dflt) &&
    !graphPlanarDecision (level13.getD 11 dflt)) = true := by
  decide +kernel

theorem props13_12 : (graphEndpointDecision (level13.getD 12 dflt) && connCheck (level13.getD 12 dflt) &&
    !graphPlanarDecision (level13.getD 12 dflt)) = true := by
  decide +kernel

theorem props13_13 : (graphEndpointDecision (level13.getD 13 dflt) && connCheck (level13.getD 13 dflt) &&
    !graphPlanarDecision (level13.getD 13 dflt)) = true := by
  decide +kernel

theorem props13_14 : (graphEndpointDecision (level13.getD 14 dflt) && connCheck (level13.getD 14 dflt) &&
    !graphPlanarDecision (level13.getD 14 dflt)) = true := by
  decide +kernel

theorem props13_15 : (graphEndpointDecision (level13.getD 15 dflt) && connCheck (level13.getD 15 dflt) &&
    !graphPlanarDecision (level13.getD 15 dflt)) = true := by
  decide +kernel

theorem props13_16 : (graphEndpointDecision (level13.getD 16 dflt) && connCheck (level13.getD 16 dflt) &&
    !graphPlanarDecision (level13.getD 16 dflt)) = true := by
  decide +kernel

theorem props13_17 : (graphEndpointDecision (level13.getD 17 dflt) && connCheck (level13.getD 17 dflt) &&
    !graphPlanarDecision (level13.getD 17 dflt)) = true := by
  decide +kernel

theorem props13_18 : (graphEndpointDecision (level13.getD 18 dflt) && connCheck (level13.getD 18 dflt) &&
    !graphPlanarDecision (level13.getD 18 dflt)) = true := by
  decide +kernel

theorem props13_19 : (graphEndpointDecision (level13.getD 19 dflt) && connCheck (level13.getD 19 dflt) &&
    !graphPlanarDecision (level13.getD 19 dflt)) = true := by
  decide +kernel

theorem props13_chunk1 : ∀ i ∈ List.range' 10 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_10, props13_11, props13_12, props13_13, props13_14, props13_15, props13_16, props13_17, props13_18, props13_19]

end SymPlGH.Paper.Census
