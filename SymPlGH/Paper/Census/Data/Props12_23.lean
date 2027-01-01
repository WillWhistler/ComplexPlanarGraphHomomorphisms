module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props12_230 : (graphEndpointDecision (level12.getD 230 dflt) && connCheck (level12.getD 230 dflt) &&
    !graphPlanarDecision (level12.getD 230 dflt)) = true := by
  decide +kernel

theorem props12_231 : (graphEndpointDecision (level12.getD 231 dflt) && connCheck (level12.getD 231 dflt) &&
    !graphPlanarDecision (level12.getD 231 dflt)) = true := by
  decide +kernel

theorem props12_232 : (graphEndpointDecision (level12.getD 232 dflt) && connCheck (level12.getD 232 dflt) &&
    !graphPlanarDecision (level12.getD 232 dflt)) = true := by
  decide +kernel

theorem props12_233 : (graphEndpointDecision (level12.getD 233 dflt) && connCheck (level12.getD 233 dflt) &&
    !graphPlanarDecision (level12.getD 233 dflt)) = true := by
  decide +kernel

theorem props12_234 : (graphEndpointDecision (level12.getD 234 dflt) && connCheck (level12.getD 234 dflt) &&
    !graphPlanarDecision (level12.getD 234 dflt)) = true := by
  decide +kernel

theorem props12_235 : (graphEndpointDecision (level12.getD 235 dflt) && connCheck (level12.getD 235 dflt) &&
    !graphPlanarDecision (level12.getD 235 dflt)) = true := by
  decide +kernel

theorem props12_236 : (graphEndpointDecision (level12.getD 236 dflt) && connCheck (level12.getD 236 dflt) &&
    !graphPlanarDecision (level12.getD 236 dflt)) = true := by
  decide +kernel

theorem props12_237 : (graphEndpointDecision (level12.getD 237 dflt) && connCheck (level12.getD 237 dflt) &&
    !graphPlanarDecision (level12.getD 237 dflt)) = true := by
  decide +kernel

theorem props12_238 : (graphEndpointDecision (level12.getD 238 dflt) && connCheck (level12.getD 238 dflt) &&
    !graphPlanarDecision (level12.getD 238 dflt)) = true := by
  decide +kernel

theorem props12_239 : (graphEndpointDecision (level12.getD 239 dflt) && connCheck (level12.getD 239 dflt) &&
    !graphPlanarDecision (level12.getD 239 dflt)) = true := by
  decide +kernel

theorem props12_chunk23 : ∀ i ∈ List.range' 230 10, (graphEndpointDecision (level12.getD i dflt) && connCheck (level12.getD i dflt) &&
    !graphPlanarDecision (level12.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 230 ∨ i = 231 ∨ i = 232 ∨ i = 233 ∨ i = 234 ∨ i = 235 ∨ i = 236 ∨ i = 237 ∨ i = 238 ∨ i = 239 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props12_230, props12_231, props12_232, props12_233, props12_234, props12_235, props12_236, props12_237, props12_238, props12_239]

end SymPlGH.Paper.Census
