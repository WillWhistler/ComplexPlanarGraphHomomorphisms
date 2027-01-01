module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_200 : (graphEndpointDecision (level13.getD 200 dflt) && connCheck (level13.getD 200 dflt) &&
    !graphPlanarDecision (level13.getD 200 dflt)) = true := by
  decide +kernel

theorem props13_201 : (graphEndpointDecision (level13.getD 201 dflt) && connCheck (level13.getD 201 dflt) &&
    !graphPlanarDecision (level13.getD 201 dflt)) = true := by
  decide +kernel

theorem props13_202 : (graphEndpointDecision (level13.getD 202 dflt) && connCheck (level13.getD 202 dflt) &&
    !graphPlanarDecision (level13.getD 202 dflt)) = true := by
  decide +kernel

theorem props13_203 : (graphEndpointDecision (level13.getD 203 dflt) && connCheck (level13.getD 203 dflt) &&
    !graphPlanarDecision (level13.getD 203 dflt)) = true := by
  decide +kernel

theorem props13_204 : (graphEndpointDecision (level13.getD 204 dflt) && connCheck (level13.getD 204 dflt) &&
    !graphPlanarDecision (level13.getD 204 dflt)) = true := by
  decide +kernel

theorem props13_205 : (graphEndpointDecision (level13.getD 205 dflt) && connCheck (level13.getD 205 dflt) &&
    !graphPlanarDecision (level13.getD 205 dflt)) = true := by
  decide +kernel

theorem props13_206 : (graphEndpointDecision (level13.getD 206 dflt) && connCheck (level13.getD 206 dflt) &&
    !graphPlanarDecision (level13.getD 206 dflt)) = true := by
  decide +kernel

theorem props13_207 : (graphEndpointDecision (level13.getD 207 dflt) && connCheck (level13.getD 207 dflt) &&
    !graphPlanarDecision (level13.getD 207 dflt)) = true := by
  decide +kernel

theorem props13_208 : (graphEndpointDecision (level13.getD 208 dflt) && connCheck (level13.getD 208 dflt) &&
    !graphPlanarDecision (level13.getD 208 dflt)) = true := by
  decide +kernel

theorem props13_209 : (graphEndpointDecision (level13.getD 209 dflt) && connCheck (level13.getD 209 dflt) &&
    !graphPlanarDecision (level13.getD 209 dflt)) = true := by
  decide +kernel

theorem props13_chunk20 : ∀ i ∈ List.range' 200 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 200 ∨ i = 201 ∨ i = 202 ∨ i = 203 ∨ i = 204 ∨ i = 205 ∨ i = 206 ∨ i = 207 ∨ i = 208 ∨ i = 209 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_200, props13_201, props13_202, props13_203, props13_204, props13_205, props13_206, props13_207, props13_208, props13_209]

end SymPlGH.Paper.Census
