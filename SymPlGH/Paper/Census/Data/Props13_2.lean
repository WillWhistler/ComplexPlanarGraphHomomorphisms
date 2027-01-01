module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_20 : (graphEndpointDecision (level13.getD 20 dflt) && connCheck (level13.getD 20 dflt) &&
    !graphPlanarDecision (level13.getD 20 dflt)) = true := by
  decide +kernel

theorem props13_21 : (graphEndpointDecision (level13.getD 21 dflt) && connCheck (level13.getD 21 dflt) &&
    !graphPlanarDecision (level13.getD 21 dflt)) = true := by
  decide +kernel

theorem props13_22 : (graphEndpointDecision (level13.getD 22 dflt) && connCheck (level13.getD 22 dflt) &&
    !graphPlanarDecision (level13.getD 22 dflt)) = true := by
  decide +kernel

theorem props13_23 : (graphEndpointDecision (level13.getD 23 dflt) && connCheck (level13.getD 23 dflt) &&
    !graphPlanarDecision (level13.getD 23 dflt)) = true := by
  decide +kernel

theorem props13_24 : (graphEndpointDecision (level13.getD 24 dflt) && connCheck (level13.getD 24 dflt) &&
    !graphPlanarDecision (level13.getD 24 dflt)) = true := by
  decide +kernel

theorem props13_25 : (graphEndpointDecision (level13.getD 25 dflt) && connCheck (level13.getD 25 dflt) &&
    !graphPlanarDecision (level13.getD 25 dflt)) = true := by
  decide +kernel

theorem props13_26 : (graphEndpointDecision (level13.getD 26 dflt) && connCheck (level13.getD 26 dflt) &&
    !graphPlanarDecision (level13.getD 26 dflt)) = true := by
  decide +kernel

theorem props13_27 : (graphEndpointDecision (level13.getD 27 dflt) && connCheck (level13.getD 27 dflt) &&
    !graphPlanarDecision (level13.getD 27 dflt)) = true := by
  decide +kernel

theorem props13_28 : (graphEndpointDecision (level13.getD 28 dflt) && connCheck (level13.getD 28 dflt) &&
    !graphPlanarDecision (level13.getD 28 dflt)) = true := by
  decide +kernel

theorem props13_29 : (graphEndpointDecision (level13.getD 29 dflt) && connCheck (level13.getD 29 dflt) &&
    !graphPlanarDecision (level13.getD 29 dflt)) = true := by
  decide +kernel

theorem props13_chunk2 : ∀ i ∈ List.range' 20 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_20, props13_21, props13_22, props13_23, props13_24, props13_25, props13_26, props13_27, props13_28, props13_29]

end SymPlGH.Paper.Census
