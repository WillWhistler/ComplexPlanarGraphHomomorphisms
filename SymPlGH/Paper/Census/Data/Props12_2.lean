module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props12_20 : (graphEndpointDecision (level12.getD 20 dflt) && connCheck (level12.getD 20 dflt) &&
    !graphPlanarDecision (level12.getD 20 dflt)) = true := by
  decide +kernel

theorem props12_21 : (graphEndpointDecision (level12.getD 21 dflt) && connCheck (level12.getD 21 dflt) &&
    !graphPlanarDecision (level12.getD 21 dflt)) = true := by
  decide +kernel

theorem props12_22 : (graphEndpointDecision (level12.getD 22 dflt) && connCheck (level12.getD 22 dflt) &&
    !graphPlanarDecision (level12.getD 22 dflt)) = true := by
  decide +kernel

theorem props12_23 : (graphEndpointDecision (level12.getD 23 dflt) && connCheck (level12.getD 23 dflt) &&
    !graphPlanarDecision (level12.getD 23 dflt)) = true := by
  decide +kernel

theorem props12_24 : (graphEndpointDecision (level12.getD 24 dflt) && connCheck (level12.getD 24 dflt) &&
    !graphPlanarDecision (level12.getD 24 dflt)) = true := by
  decide +kernel

theorem props12_25 : (graphEndpointDecision (level12.getD 25 dflt) && connCheck (level12.getD 25 dflt) &&
    !graphPlanarDecision (level12.getD 25 dflt)) = true := by
  decide +kernel

theorem props12_26 : (graphEndpointDecision (level12.getD 26 dflt) && connCheck (level12.getD 26 dflt) &&
    !graphPlanarDecision (level12.getD 26 dflt)) = true := by
  decide +kernel

theorem props12_27 : (graphEndpointDecision (level12.getD 27 dflt) && connCheck (level12.getD 27 dflt) &&
    !graphPlanarDecision (level12.getD 27 dflt)) = true := by
  decide +kernel

theorem props12_28 : (graphEndpointDecision (level12.getD 28 dflt) && connCheck (level12.getD 28 dflt) &&
    !graphPlanarDecision (level12.getD 28 dflt)) = true := by
  decide +kernel

theorem props12_29 : (graphEndpointDecision (level12.getD 29 dflt) && connCheck (level12.getD 29 dflt) &&
    !graphPlanarDecision (level12.getD 29 dflt)) = true := by
  decide +kernel

theorem props12_chunk2 : ∀ i ∈ List.range' 20 10, (graphEndpointDecision (level12.getD i dflt) && connCheck (level12.getD i dflt) &&
    !graphPlanarDecision (level12.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props12_20, props12_21, props12_22, props12_23, props12_24, props12_25, props12_26, props12_27, props12_28, props12_29]

end SymPlGH.Paper.Census
