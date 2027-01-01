module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_4210 : (graphEndpointDecision (level13.getD 4210 dflt) && connCheck (level13.getD 4210 dflt) &&
    !graphPlanarDecision (level13.getD 4210 dflt)) = true := by
  decide +kernel

theorem props13_4211 : (graphEndpointDecision (level13.getD 4211 dflt) && connCheck (level13.getD 4211 dflt) &&
    !graphPlanarDecision (level13.getD 4211 dflt)) = true := by
  decide +kernel

theorem props13_4212 : (graphEndpointDecision (level13.getD 4212 dflt) && connCheck (level13.getD 4212 dflt) &&
    !graphPlanarDecision (level13.getD 4212 dflt)) = true := by
  decide +kernel

theorem props13_4213 : (graphEndpointDecision (level13.getD 4213 dflt) && connCheck (level13.getD 4213 dflt) &&
    !graphPlanarDecision (level13.getD 4213 dflt)) = true := by
  decide +kernel

theorem props13_4214 : (graphEndpointDecision (level13.getD 4214 dflt) && connCheck (level13.getD 4214 dflt) &&
    !graphPlanarDecision (level13.getD 4214 dflt)) = true := by
  decide +kernel

theorem props13_4215 : (graphEndpointDecision (level13.getD 4215 dflt) && connCheck (level13.getD 4215 dflt) &&
    !graphPlanarDecision (level13.getD 4215 dflt)) = true := by
  decide +kernel

theorem props13_4216 : (graphEndpointDecision (level13.getD 4216 dflt) && connCheck (level13.getD 4216 dflt) &&
    !graphPlanarDecision (level13.getD 4216 dflt)) = true := by
  decide +kernel

theorem props13_4217 : (graphEndpointDecision (level13.getD 4217 dflt) && connCheck (level13.getD 4217 dflt) &&
    !graphPlanarDecision (level13.getD 4217 dflt)) = true := by
  decide +kernel

theorem props13_4218 : (graphEndpointDecision (level13.getD 4218 dflt) && connCheck (level13.getD 4218 dflt) &&
    !graphPlanarDecision (level13.getD 4218 dflt)) = true := by
  decide +kernel

theorem props13_4219 : (graphEndpointDecision (level13.getD 4219 dflt) && connCheck (level13.getD 4219 dflt) &&
    !graphPlanarDecision (level13.getD 4219 dflt)) = true := by
  decide +kernel

theorem props13_chunk421 : ∀ i ∈ List.range' 4210 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 4210 ∨ i = 4211 ∨ i = 4212 ∨ i = 4213 ∨ i = 4214 ∨ i = 4215 ∨ i = 4216 ∨ i = 4217 ∨ i = 4218 ∨ i = 4219 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_4210, props13_4211, props13_4212, props13_4213, props13_4214, props13_4215, props13_4216, props13_4217, props13_4218, props13_4219]

end SymPlGH.Paper.Census
