module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props12_10 : (graphEndpointDecision (level12.getD 10 dflt) && connCheck (level12.getD 10 dflt) &&
    !graphPlanarDecision (level12.getD 10 dflt)) = true := by
  decide +kernel

theorem props12_11 : (graphEndpointDecision (level12.getD 11 dflt) && connCheck (level12.getD 11 dflt) &&
    !graphPlanarDecision (level12.getD 11 dflt)) = true := by
  decide +kernel

theorem props12_12 : (graphEndpointDecision (level12.getD 12 dflt) && connCheck (level12.getD 12 dflt) &&
    !graphPlanarDecision (level12.getD 12 dflt)) = true := by
  decide +kernel

theorem props12_13 : (graphEndpointDecision (level12.getD 13 dflt) && connCheck (level12.getD 13 dflt) &&
    !graphPlanarDecision (level12.getD 13 dflt)) = true := by
  decide +kernel

theorem props12_14 : (graphEndpointDecision (level12.getD 14 dflt) && connCheck (level12.getD 14 dflt) &&
    !graphPlanarDecision (level12.getD 14 dflt)) = true := by
  decide +kernel

theorem props12_15 : (graphEndpointDecision (level12.getD 15 dflt) && connCheck (level12.getD 15 dflt) &&
    !graphPlanarDecision (level12.getD 15 dflt)) = true := by
  decide +kernel

theorem props12_16 : (graphEndpointDecision (level12.getD 16 dflt) && connCheck (level12.getD 16 dflt) &&
    !graphPlanarDecision (level12.getD 16 dflt)) = true := by
  decide +kernel

theorem props12_17 : (graphEndpointDecision (level12.getD 17 dflt) && connCheck (level12.getD 17 dflt) &&
    !graphPlanarDecision (level12.getD 17 dflt)) = true := by
  decide +kernel

theorem props12_18 : (graphEndpointDecision (level12.getD 18 dflt) && connCheck (level12.getD 18 dflt) &&
    !graphPlanarDecision (level12.getD 18 dflt)) = true := by
  decide +kernel

theorem props12_19 : (graphEndpointDecision (level12.getD 19 dflt) && connCheck (level12.getD 19 dflt) &&
    !graphPlanarDecision (level12.getD 19 dflt)) = true := by
  decide +kernel

theorem props12_chunk1 : ∀ i ∈ List.range' 10 10, (graphEndpointDecision (level12.getD i dflt) && connCheck (level12.getD i dflt) &&
    !graphPlanarDecision (level12.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props12_10, props12_11, props12_12, props12_13, props12_14, props12_15, props12_16, props12_17, props12_18, props12_19]

end SymPlGH.Paper.Census
