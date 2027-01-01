module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props12_200 : (graphEndpointDecision (level12.getD 200 dflt) && connCheck (level12.getD 200 dflt) &&
    !graphPlanarDecision (level12.getD 200 dflt)) = true := by
  decide +kernel

theorem props12_201 : (graphEndpointDecision (level12.getD 201 dflt) && connCheck (level12.getD 201 dflt) &&
    !graphPlanarDecision (level12.getD 201 dflt)) = true := by
  decide +kernel

theorem props12_202 : (graphEndpointDecision (level12.getD 202 dflt) && connCheck (level12.getD 202 dflt) &&
    !graphPlanarDecision (level12.getD 202 dflt)) = true := by
  decide +kernel

theorem props12_203 : (graphEndpointDecision (level12.getD 203 dflt) && connCheck (level12.getD 203 dflt) &&
    !graphPlanarDecision (level12.getD 203 dflt)) = true := by
  decide +kernel

theorem props12_204 : (graphEndpointDecision (level12.getD 204 dflt) && connCheck (level12.getD 204 dflt) &&
    !graphPlanarDecision (level12.getD 204 dflt)) = true := by
  decide +kernel

theorem props12_205 : (graphEndpointDecision (level12.getD 205 dflt) && connCheck (level12.getD 205 dflt) &&
    !graphPlanarDecision (level12.getD 205 dflt)) = true := by
  decide +kernel

theorem props12_206 : (graphEndpointDecision (level12.getD 206 dflt) && connCheck (level12.getD 206 dflt) &&
    !graphPlanarDecision (level12.getD 206 dflt)) = true := by
  decide +kernel

theorem props12_207 : (graphEndpointDecision (level12.getD 207 dflt) && connCheck (level12.getD 207 dflt) &&
    !graphPlanarDecision (level12.getD 207 dflt)) = true := by
  decide +kernel

theorem props12_208 : (graphEndpointDecision (level12.getD 208 dflt) && connCheck (level12.getD 208 dflt) &&
    !graphPlanarDecision (level12.getD 208 dflt)) = true := by
  decide +kernel

theorem props12_209 : (graphEndpointDecision (level12.getD 209 dflt) && connCheck (level12.getD 209 dflt) &&
    !graphPlanarDecision (level12.getD 209 dflt)) = true := by
  decide +kernel

theorem props12_chunk20 : ∀ i ∈ List.range' 200 10, (graphEndpointDecision (level12.getD i dflt) && connCheck (level12.getD i dflt) &&
    !graphPlanarDecision (level12.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 200 ∨ i = 201 ∨ i = 202 ∨ i = 203 ∨ i = 204 ∨ i = 205 ∨ i = 206 ∨ i = 207 ∨ i = 208 ∨ i = 209 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props12_200, props12_201, props12_202, props12_203, props12_204, props12_205, props12_206, props12_207, props12_208, props12_209]

end SymPlGH.Paper.Census
