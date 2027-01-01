module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props12_260 : (graphEndpointDecision (level12.getD 260 dflt) && connCheck (level12.getD 260 dflt) &&
    !graphPlanarDecision (level12.getD 260 dflt)) = true := by
  decide +kernel

theorem props12_261 : (graphEndpointDecision (level12.getD 261 dflt) && connCheck (level12.getD 261 dflt) &&
    !graphPlanarDecision (level12.getD 261 dflt)) = true := by
  decide +kernel

theorem props12_262 : (graphEndpointDecision (level12.getD 262 dflt) && connCheck (level12.getD 262 dflt) &&
    !graphPlanarDecision (level12.getD 262 dflt)) = true := by
  decide +kernel

theorem props12_263 : (graphEndpointDecision (level12.getD 263 dflt) && connCheck (level12.getD 263 dflt) &&
    !graphPlanarDecision (level12.getD 263 dflt)) = true := by
  decide +kernel

theorem props12_264 : (graphEndpointDecision (level12.getD 264 dflt) && connCheck (level12.getD 264 dflt) &&
    !graphPlanarDecision (level12.getD 264 dflt)) = true := by
  decide +kernel

theorem props12_265 : (graphEndpointDecision (level12.getD 265 dflt) && connCheck (level12.getD 265 dflt) &&
    !graphPlanarDecision (level12.getD 265 dflt)) = true := by
  decide +kernel

theorem props12_266 : (graphEndpointDecision (level12.getD 266 dflt) && connCheck (level12.getD 266 dflt) &&
    !graphPlanarDecision (level12.getD 266 dflt)) = true := by
  decide +kernel

theorem props12_267 : (graphEndpointDecision (level12.getD 267 dflt) && connCheck (level12.getD 267 dflt) &&
    !graphPlanarDecision (level12.getD 267 dflt)) = true := by
  decide +kernel

theorem props12_268 : (graphEndpointDecision (level12.getD 268 dflt) && connCheck (level12.getD 268 dflt) &&
    !graphPlanarDecision (level12.getD 268 dflt)) = true := by
  decide +kernel

theorem props12_269 : (graphEndpointDecision (level12.getD 269 dflt) && connCheck (level12.getD 269 dflt) &&
    !graphPlanarDecision (level12.getD 269 dflt)) = true := by
  decide +kernel

theorem props12_chunk26 : ∀ i ∈ List.range' 260 10, (graphEndpointDecision (level12.getD i dflt) && connCheck (level12.getD i dflt) &&
    !graphPlanarDecision (level12.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 260 ∨ i = 261 ∨ i = 262 ∨ i = 263 ∨ i = 264 ∨ i = 265 ∨ i = 266 ∨ i = 267 ∨ i = 268 ∨ i = 269 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props12_260, props12_261, props12_262, props12_263, props12_264, props12_265, props12_266, props12_267, props12_268, props12_269]

end SymPlGH.Paper.Census
