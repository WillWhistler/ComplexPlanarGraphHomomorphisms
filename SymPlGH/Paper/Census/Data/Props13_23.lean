module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_230 : (graphEndpointDecision (level13.getD 230 dflt) && connCheck (level13.getD 230 dflt) &&
    !graphPlanarDecision (level13.getD 230 dflt)) = true := by
  decide +kernel

theorem props13_231 : (graphEndpointDecision (level13.getD 231 dflt) && connCheck (level13.getD 231 dflt) &&
    !graphPlanarDecision (level13.getD 231 dflt)) = true := by
  decide +kernel

theorem props13_232 : (graphEndpointDecision (level13.getD 232 dflt) && connCheck (level13.getD 232 dflt) &&
    !graphPlanarDecision (level13.getD 232 dflt)) = true := by
  decide +kernel

theorem props13_233 : (graphEndpointDecision (level13.getD 233 dflt) && connCheck (level13.getD 233 dflt) &&
    !graphPlanarDecision (level13.getD 233 dflt)) = true := by
  decide +kernel

theorem props13_234 : (graphEndpointDecision (level13.getD 234 dflt) && connCheck (level13.getD 234 dflt) &&
    !graphPlanarDecision (level13.getD 234 dflt)) = true := by
  decide +kernel

theorem props13_235 : (graphEndpointDecision (level13.getD 235 dflt) && connCheck (level13.getD 235 dflt) &&
    !graphPlanarDecision (level13.getD 235 dflt)) = true := by
  decide +kernel

theorem props13_236 : (graphEndpointDecision (level13.getD 236 dflt) && connCheck (level13.getD 236 dflt) &&
    !graphPlanarDecision (level13.getD 236 dflt)) = true := by
  decide +kernel

theorem props13_237 : (graphEndpointDecision (level13.getD 237 dflt) && connCheck (level13.getD 237 dflt) &&
    !graphPlanarDecision (level13.getD 237 dflt)) = true := by
  decide +kernel

theorem props13_238 : (graphEndpointDecision (level13.getD 238 dflt) && connCheck (level13.getD 238 dflt) &&
    !graphPlanarDecision (level13.getD 238 dflt)) = true := by
  decide +kernel

theorem props13_239 : (graphEndpointDecision (level13.getD 239 dflt) && connCheck (level13.getD 239 dflt) &&
    !graphPlanarDecision (level13.getD 239 dflt)) = true := by
  decide +kernel

theorem props13_chunk23 : ∀ i ∈ List.range' 230 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 230 ∨ i = 231 ∨ i = 232 ∨ i = 233 ∨ i = 234 ∨ i = 235 ∨ i = 236 ∨ i = 237 ∨ i = 238 ∨ i = 239 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_230, props13_231, props13_232, props13_233, props13_234, props13_235, props13_236, props13_237, props13_238, props13_239]

end SymPlGH.Paper.Census
