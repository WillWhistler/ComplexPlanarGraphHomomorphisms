module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_4230 : (graphEndpointDecision (level13.getD 4230 dflt) && connCheck (level13.getD 4230 dflt) &&
    !graphPlanarDecision (level13.getD 4230 dflt)) = true := by
  decide +kernel

theorem props13_4231 : (graphEndpointDecision (level13.getD 4231 dflt) && connCheck (level13.getD 4231 dflt) &&
    !graphPlanarDecision (level13.getD 4231 dflt)) = true := by
  decide +kernel

theorem props13_4232 : (graphEndpointDecision (level13.getD 4232 dflt) && connCheck (level13.getD 4232 dflt) &&
    !graphPlanarDecision (level13.getD 4232 dflt)) = true := by
  decide +kernel

theorem props13_4233 : (graphEndpointDecision (level13.getD 4233 dflt) && connCheck (level13.getD 4233 dflt) &&
    !graphPlanarDecision (level13.getD 4233 dflt)) = true := by
  decide +kernel

theorem props13_4234 : (graphEndpointDecision (level13.getD 4234 dflt) && connCheck (level13.getD 4234 dflt) &&
    !graphPlanarDecision (level13.getD 4234 dflt)) = true := by
  decide +kernel

theorem props13_4235 : (graphEndpointDecision (level13.getD 4235 dflt) && connCheck (level13.getD 4235 dflt) &&
    !graphPlanarDecision (level13.getD 4235 dflt)) = true := by
  decide +kernel

theorem props13_4236 : (graphEndpointDecision (level13.getD 4236 dflt) && connCheck (level13.getD 4236 dflt) &&
    !graphPlanarDecision (level13.getD 4236 dflt)) = true := by
  decide +kernel

theorem props13_4237 : (graphEndpointDecision (level13.getD 4237 dflt) && connCheck (level13.getD 4237 dflt) &&
    !graphPlanarDecision (level13.getD 4237 dflt)) = true := by
  decide +kernel

theorem props13_4238 : (graphEndpointDecision (level13.getD 4238 dflt) && connCheck (level13.getD 4238 dflt) &&
    !graphPlanarDecision (level13.getD 4238 dflt)) = true := by
  decide +kernel

theorem props13_4239 : (graphEndpointDecision (level13.getD 4239 dflt) && connCheck (level13.getD 4239 dflt) &&
    !graphPlanarDecision (level13.getD 4239 dflt)) = true := by
  decide +kernel

theorem props13_chunk423 : ∀ i ∈ List.range' 4230 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 4230 ∨ i = 4231 ∨ i = 4232 ∨ i = 4233 ∨ i = 4234 ∨ i = 4235 ∨ i = 4236 ∨ i = 4237 ∨ i = 4238 ∨ i = 4239 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_4230, props13_4231, props13_4232, props13_4233, props13_4234, props13_4235, props13_4236, props13_4237, props13_4238, props13_4239]

end SymPlGH.Paper.Census
