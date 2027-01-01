module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props12_250 : (graphEndpointDecision (level12.getD 250 dflt) && connCheck (level12.getD 250 dflt) &&
    !graphPlanarDecision (level12.getD 250 dflt)) = true := by
  decide +kernel

theorem props12_251 : (graphEndpointDecision (level12.getD 251 dflt) && connCheck (level12.getD 251 dflt) &&
    !graphPlanarDecision (level12.getD 251 dflt)) = true := by
  decide +kernel

theorem props12_252 : (graphEndpointDecision (level12.getD 252 dflt) && connCheck (level12.getD 252 dflt) &&
    !graphPlanarDecision (level12.getD 252 dflt)) = true := by
  decide +kernel

theorem props12_253 : (graphEndpointDecision (level12.getD 253 dflt) && connCheck (level12.getD 253 dflt) &&
    !graphPlanarDecision (level12.getD 253 dflt)) = true := by
  decide +kernel

theorem props12_254 : (graphEndpointDecision (level12.getD 254 dflt) && connCheck (level12.getD 254 dflt) &&
    !graphPlanarDecision (level12.getD 254 dflt)) = true := by
  decide +kernel

theorem props12_255 : (graphEndpointDecision (level12.getD 255 dflt) && connCheck (level12.getD 255 dflt) &&
    !graphPlanarDecision (level12.getD 255 dflt)) = true := by
  decide +kernel

theorem props12_256 : (graphEndpointDecision (level12.getD 256 dflt) && connCheck (level12.getD 256 dflt) &&
    !graphPlanarDecision (level12.getD 256 dflt)) = true := by
  decide +kernel

theorem props12_257 : (graphEndpointDecision (level12.getD 257 dflt) && connCheck (level12.getD 257 dflt) &&
    !graphPlanarDecision (level12.getD 257 dflt)) = true := by
  decide +kernel

theorem props12_258 : (graphEndpointDecision (level12.getD 258 dflt) && connCheck (level12.getD 258 dflt) &&
    !graphPlanarDecision (level12.getD 258 dflt)) = true := by
  decide +kernel

theorem props12_259 : (graphEndpointDecision (level12.getD 259 dflt) && connCheck (level12.getD 259 dflt) &&
    !graphPlanarDecision (level12.getD 259 dflt)) = true := by
  decide +kernel

theorem props12_chunk25 : ∀ i ∈ List.range' 250 10, (graphEndpointDecision (level12.getD i dflt) && connCheck (level12.getD i dflt) &&
    !graphPlanarDecision (level12.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 250 ∨ i = 251 ∨ i = 252 ∨ i = 253 ∨ i = 254 ∨ i = 255 ∨ i = 256 ∨ i = 257 ∨ i = 258 ∨ i = 259 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props12_250, props12_251, props12_252, props12_253, props12_254, props12_255, props12_256, props12_257, props12_258, props12_259]

end SymPlGH.Paper.Census
