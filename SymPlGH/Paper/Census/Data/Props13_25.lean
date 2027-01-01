module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_250 : (graphEndpointDecision (level13.getD 250 dflt) && connCheck (level13.getD 250 dflt) &&
    !graphPlanarDecision (level13.getD 250 dflt)) = true := by
  decide +kernel

theorem props13_251 : (graphEndpointDecision (level13.getD 251 dflt) && connCheck (level13.getD 251 dflt) &&
    !graphPlanarDecision (level13.getD 251 dflt)) = true := by
  decide +kernel

theorem props13_252 : (graphEndpointDecision (level13.getD 252 dflt) && connCheck (level13.getD 252 dflt) &&
    !graphPlanarDecision (level13.getD 252 dflt)) = true := by
  decide +kernel

theorem props13_253 : (graphEndpointDecision (level13.getD 253 dflt) && connCheck (level13.getD 253 dflt) &&
    !graphPlanarDecision (level13.getD 253 dflt)) = true := by
  decide +kernel

theorem props13_254 : (graphEndpointDecision (level13.getD 254 dflt) && connCheck (level13.getD 254 dflt) &&
    !graphPlanarDecision (level13.getD 254 dflt)) = true := by
  decide +kernel

theorem props13_255 : (graphEndpointDecision (level13.getD 255 dflt) && connCheck (level13.getD 255 dflt) &&
    !graphPlanarDecision (level13.getD 255 dflt)) = true := by
  decide +kernel

theorem props13_256 : (graphEndpointDecision (level13.getD 256 dflt) && connCheck (level13.getD 256 dflt) &&
    !graphPlanarDecision (level13.getD 256 dflt)) = true := by
  decide +kernel

theorem props13_257 : (graphEndpointDecision (level13.getD 257 dflt) && connCheck (level13.getD 257 dflt) &&
    !graphPlanarDecision (level13.getD 257 dflt)) = true := by
  decide +kernel

theorem props13_258 : (graphEndpointDecision (level13.getD 258 dflt) && connCheck (level13.getD 258 dflt) &&
    !graphPlanarDecision (level13.getD 258 dflt)) = true := by
  decide +kernel

theorem props13_259 : (graphEndpointDecision (level13.getD 259 dflt) && connCheck (level13.getD 259 dflt) &&
    !graphPlanarDecision (level13.getD 259 dflt)) = true := by
  decide +kernel

theorem props13_chunk25 : ∀ i ∈ List.range' 250 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 250 ∨ i = 251 ∨ i = 252 ∨ i = 253 ∨ i = 254 ∨ i = 255 ∨ i = 256 ∨ i = 257 ∨ i = 258 ∨ i = 259 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_250, props13_251, props13_252, props13_253, props13_254, props13_255, props13_256, props13_257, props13_258, props13_259]

end SymPlGH.Paper.Census
