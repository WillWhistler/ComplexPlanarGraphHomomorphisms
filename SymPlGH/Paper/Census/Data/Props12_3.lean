module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props12_30 : (graphEndpointDecision (level12.getD 30 dflt) && connCheck (level12.getD 30 dflt) &&
    !graphPlanarDecision (level12.getD 30 dflt)) = true := by
  decide +kernel

theorem props12_31 : (graphEndpointDecision (level12.getD 31 dflt) && connCheck (level12.getD 31 dflt) &&
    !graphPlanarDecision (level12.getD 31 dflt)) = true := by
  decide +kernel

theorem props12_32 : (graphEndpointDecision (level12.getD 32 dflt) && connCheck (level12.getD 32 dflt) &&
    !graphPlanarDecision (level12.getD 32 dflt)) = true := by
  decide +kernel

theorem props12_33 : (graphEndpointDecision (level12.getD 33 dflt) && connCheck (level12.getD 33 dflt) &&
    !graphPlanarDecision (level12.getD 33 dflt)) = true := by
  decide +kernel

theorem props12_34 : (graphEndpointDecision (level12.getD 34 dflt) && connCheck (level12.getD 34 dflt) &&
    !graphPlanarDecision (level12.getD 34 dflt)) = true := by
  decide +kernel

theorem props12_35 : (graphEndpointDecision (level12.getD 35 dflt) && connCheck (level12.getD 35 dflt) &&
    !graphPlanarDecision (level12.getD 35 dflt)) = true := by
  decide +kernel

theorem props12_36 : (graphEndpointDecision (level12.getD 36 dflt) && connCheck (level12.getD 36 dflt) &&
    !graphPlanarDecision (level12.getD 36 dflt)) = true := by
  decide +kernel

theorem props12_37 : (graphEndpointDecision (level12.getD 37 dflt) && connCheck (level12.getD 37 dflt) &&
    !graphPlanarDecision (level12.getD 37 dflt)) = true := by
  decide +kernel

theorem props12_38 : (graphEndpointDecision (level12.getD 38 dflt) && connCheck (level12.getD 38 dflt) &&
    !graphPlanarDecision (level12.getD 38 dflt)) = true := by
  decide +kernel

theorem props12_39 : (graphEndpointDecision (level12.getD 39 dflt) && connCheck (level12.getD 39 dflt) &&
    !graphPlanarDecision (level12.getD 39 dflt)) = true := by
  decide +kernel

theorem props12_chunk3 : ∀ i ∈ List.range' 30 10, (graphEndpointDecision (level12.getD i dflt) && connCheck (level12.getD i dflt) &&
    !graphPlanarDecision (level12.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props12_30, props12_31, props12_32, props12_33, props12_34, props12_35, props12_36, props12_37, props12_38, props12_39]

end SymPlGH.Paper.Census
