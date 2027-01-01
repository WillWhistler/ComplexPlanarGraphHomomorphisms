module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_4140 : (graphEndpointDecision (level13.getD 4140 dflt) && connCheck (level13.getD 4140 dflt) &&
    !graphPlanarDecision (level13.getD 4140 dflt)) = true := by
  decide +kernel

theorem props13_4141 : (graphEndpointDecision (level13.getD 4141 dflt) && connCheck (level13.getD 4141 dflt) &&
    !graphPlanarDecision (level13.getD 4141 dflt)) = true := by
  decide +kernel

theorem props13_4142 : (graphEndpointDecision (level13.getD 4142 dflt) && connCheck (level13.getD 4142 dflt) &&
    !graphPlanarDecision (level13.getD 4142 dflt)) = true := by
  decide +kernel

theorem props13_4143 : (graphEndpointDecision (level13.getD 4143 dflt) && connCheck (level13.getD 4143 dflt) &&
    !graphPlanarDecision (level13.getD 4143 dflt)) = true := by
  decide +kernel

theorem props13_4144 : (graphEndpointDecision (level13.getD 4144 dflt) && connCheck (level13.getD 4144 dflt) &&
    !graphPlanarDecision (level13.getD 4144 dflt)) = true := by
  decide +kernel

theorem props13_4145 : (graphEndpointDecision (level13.getD 4145 dflt) && connCheck (level13.getD 4145 dflt) &&
    !graphPlanarDecision (level13.getD 4145 dflt)) = true := by
  decide +kernel

theorem props13_4146 : (graphEndpointDecision (level13.getD 4146 dflt) && connCheck (level13.getD 4146 dflt) &&
    !graphPlanarDecision (level13.getD 4146 dflt)) = true := by
  decide +kernel

theorem props13_4147 : (graphEndpointDecision (level13.getD 4147 dflt) && connCheck (level13.getD 4147 dflt) &&
    !graphPlanarDecision (level13.getD 4147 dflt)) = true := by
  decide +kernel

theorem props13_4148 : (graphEndpointDecision (level13.getD 4148 dflt) && connCheck (level13.getD 4148 dflt) &&
    !graphPlanarDecision (level13.getD 4148 dflt)) = true := by
  decide +kernel

theorem props13_4149 : (graphEndpointDecision (level13.getD 4149 dflt) && connCheck (level13.getD 4149 dflt) &&
    !graphPlanarDecision (level13.getD 4149 dflt)) = true := by
  decide +kernel

theorem props13_chunk414 : ∀ i ∈ List.range' 4140 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 4140 ∨ i = 4141 ∨ i = 4142 ∨ i = 4143 ∨ i = 4144 ∨ i = 4145 ∨ i = 4146 ∨ i = 4147 ∨ i = 4148 ∨ i = 4149 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_4140, props13_4141, props13_4142, props13_4143, props13_4144, props13_4145, props13_4146, props13_4147, props13_4148, props13_4149]

end SymPlGH.Paper.Census
