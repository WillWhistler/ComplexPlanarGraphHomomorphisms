module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_30 : (graphEndpointDecision (level13.getD 30 dflt) && connCheck (level13.getD 30 dflt) &&
    !graphPlanarDecision (level13.getD 30 dflt)) = true := by
  decide +kernel

theorem props13_31 : (graphEndpointDecision (level13.getD 31 dflt) && connCheck (level13.getD 31 dflt) &&
    !graphPlanarDecision (level13.getD 31 dflt)) = true := by
  decide +kernel

theorem props13_32 : (graphEndpointDecision (level13.getD 32 dflt) && connCheck (level13.getD 32 dflt) &&
    !graphPlanarDecision (level13.getD 32 dflt)) = true := by
  decide +kernel

theorem props13_33 : (graphEndpointDecision (level13.getD 33 dflt) && connCheck (level13.getD 33 dflt) &&
    !graphPlanarDecision (level13.getD 33 dflt)) = true := by
  decide +kernel

theorem props13_34 : (graphEndpointDecision (level13.getD 34 dflt) && connCheck (level13.getD 34 dflt) &&
    !graphPlanarDecision (level13.getD 34 dflt)) = true := by
  decide +kernel

theorem props13_35 : (graphEndpointDecision (level13.getD 35 dflt) && connCheck (level13.getD 35 dflt) &&
    !graphPlanarDecision (level13.getD 35 dflt)) = true := by
  decide +kernel

theorem props13_36 : (graphEndpointDecision (level13.getD 36 dflt) && connCheck (level13.getD 36 dflt) &&
    !graphPlanarDecision (level13.getD 36 dflt)) = true := by
  decide +kernel

theorem props13_37 : (graphEndpointDecision (level13.getD 37 dflt) && connCheck (level13.getD 37 dflt) &&
    !graphPlanarDecision (level13.getD 37 dflt)) = true := by
  decide +kernel

theorem props13_38 : (graphEndpointDecision (level13.getD 38 dflt) && connCheck (level13.getD 38 dflt) &&
    !graphPlanarDecision (level13.getD 38 dflt)) = true := by
  decide +kernel

theorem props13_39 : (graphEndpointDecision (level13.getD 39 dflt) && connCheck (level13.getD 39 dflt) &&
    !graphPlanarDecision (level13.getD 39 dflt)) = true := by
  decide +kernel

theorem props13_chunk3 : ∀ i ∈ List.range' 30 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_30, props13_31, props13_32, props13_33, props13_34, props13_35, props13_36, props13_37, props13_38, props13_39]

end SymPlGH.Paper.Census
