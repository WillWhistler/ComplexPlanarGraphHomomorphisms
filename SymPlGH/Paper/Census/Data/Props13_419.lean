module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_4190 : (graphEndpointDecision (level13.getD 4190 dflt) && connCheck (level13.getD 4190 dflt) &&
    !graphPlanarDecision (level13.getD 4190 dflt)) = true := by
  decide +kernel

theorem props13_4191 : (graphEndpointDecision (level13.getD 4191 dflt) && connCheck (level13.getD 4191 dflt) &&
    !graphPlanarDecision (level13.getD 4191 dflt)) = true := by
  decide +kernel

theorem props13_4192 : (graphEndpointDecision (level13.getD 4192 dflt) && connCheck (level13.getD 4192 dflt) &&
    !graphPlanarDecision (level13.getD 4192 dflt)) = true := by
  decide +kernel

theorem props13_4193 : (graphEndpointDecision (level13.getD 4193 dflt) && connCheck (level13.getD 4193 dflt) &&
    !graphPlanarDecision (level13.getD 4193 dflt)) = true := by
  decide +kernel

theorem props13_4194 : (graphEndpointDecision (level13.getD 4194 dflt) && connCheck (level13.getD 4194 dflt) &&
    !graphPlanarDecision (level13.getD 4194 dflt)) = true := by
  decide +kernel

theorem props13_4195 : (graphEndpointDecision (level13.getD 4195 dflt) && connCheck (level13.getD 4195 dflt) &&
    !graphPlanarDecision (level13.getD 4195 dflt)) = true := by
  decide +kernel

theorem props13_4196 : (graphEndpointDecision (level13.getD 4196 dflt) && connCheck (level13.getD 4196 dflt) &&
    !graphPlanarDecision (level13.getD 4196 dflt)) = true := by
  decide +kernel

theorem props13_4197 : (graphEndpointDecision (level13.getD 4197 dflt) && connCheck (level13.getD 4197 dflt) &&
    !graphPlanarDecision (level13.getD 4197 dflt)) = true := by
  decide +kernel

theorem props13_4198 : (graphEndpointDecision (level13.getD 4198 dflt) && connCheck (level13.getD 4198 dflt) &&
    !graphPlanarDecision (level13.getD 4198 dflt)) = true := by
  decide +kernel

theorem props13_4199 : (graphEndpointDecision (level13.getD 4199 dflt) && connCheck (level13.getD 4199 dflt) &&
    !graphPlanarDecision (level13.getD 4199 dflt)) = true := by
  decide +kernel

theorem props13_chunk419 : ∀ i ∈ List.range' 4190 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 4190 ∨ i = 4191 ∨ i = 4192 ∨ i = 4193 ∨ i = 4194 ∨ i = 4195 ∨ i = 4196 ∨ i = 4197 ∨ i = 4198 ∨ i = 4199 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_4190, props13_4191, props13_4192, props13_4193, props13_4194, props13_4195, props13_4196, props13_4197, props13_4198, props13_4199]

end SymPlGH.Paper.Census
