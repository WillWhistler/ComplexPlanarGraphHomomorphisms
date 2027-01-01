module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_4120 : (graphEndpointDecision (level13.getD 4120 dflt) && connCheck (level13.getD 4120 dflt) &&
    !graphPlanarDecision (level13.getD 4120 dflt)) = true := by
  decide +kernel

theorem props13_4121 : (graphEndpointDecision (level13.getD 4121 dflt) && connCheck (level13.getD 4121 dflt) &&
    !graphPlanarDecision (level13.getD 4121 dflt)) = true := by
  decide +kernel

theorem props13_4122 : (graphEndpointDecision (level13.getD 4122 dflt) && connCheck (level13.getD 4122 dflt) &&
    !graphPlanarDecision (level13.getD 4122 dflt)) = true := by
  decide +kernel

theorem props13_4123 : (graphEndpointDecision (level13.getD 4123 dflt) && connCheck (level13.getD 4123 dflt) &&
    !graphPlanarDecision (level13.getD 4123 dflt)) = true := by
  decide +kernel

theorem props13_4124 : (graphEndpointDecision (level13.getD 4124 dflt) && connCheck (level13.getD 4124 dflt) &&
    !graphPlanarDecision (level13.getD 4124 dflt)) = true := by
  decide +kernel

theorem props13_4125 : (graphEndpointDecision (level13.getD 4125 dflt) && connCheck (level13.getD 4125 dflt) &&
    !graphPlanarDecision (level13.getD 4125 dflt)) = true := by
  decide +kernel

theorem props13_4126 : (graphEndpointDecision (level13.getD 4126 dflt) && connCheck (level13.getD 4126 dflt) &&
    !graphPlanarDecision (level13.getD 4126 dflt)) = true := by
  decide +kernel

theorem props13_4127 : (graphEndpointDecision (level13.getD 4127 dflt) && connCheck (level13.getD 4127 dflt) &&
    !graphPlanarDecision (level13.getD 4127 dflt)) = true := by
  decide +kernel

theorem props13_4128 : (graphEndpointDecision (level13.getD 4128 dflt) && connCheck (level13.getD 4128 dflt) &&
    !graphPlanarDecision (level13.getD 4128 dflt)) = true := by
  decide +kernel

theorem props13_4129 : (graphEndpointDecision (level13.getD 4129 dflt) && connCheck (level13.getD 4129 dflt) &&
    !graphPlanarDecision (level13.getD 4129 dflt)) = true := by
  decide +kernel

theorem props13_chunk412 : ∀ i ∈ List.range' 4120 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 4120 ∨ i = 4121 ∨ i = 4122 ∨ i = 4123 ∨ i = 4124 ∨ i = 4125 ∨ i = 4126 ∨ i = 4127 ∨ i = 4128 ∨ i = 4129 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_4120, props13_4121, props13_4122, props13_4123, props13_4124, props13_4125, props13_4126, props13_4127, props13_4128, props13_4129]

end SymPlGH.Paper.Census
