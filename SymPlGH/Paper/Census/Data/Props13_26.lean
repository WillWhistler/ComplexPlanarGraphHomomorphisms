module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_260 : (graphEndpointDecision (level13.getD 260 dflt) && connCheck (level13.getD 260 dflt) &&
    !graphPlanarDecision (level13.getD 260 dflt)) = true := by
  decide +kernel

theorem props13_261 : (graphEndpointDecision (level13.getD 261 dflt) && connCheck (level13.getD 261 dflt) &&
    !graphPlanarDecision (level13.getD 261 dflt)) = true := by
  decide +kernel

theorem props13_262 : (graphEndpointDecision (level13.getD 262 dflt) && connCheck (level13.getD 262 dflt) &&
    !graphPlanarDecision (level13.getD 262 dflt)) = true := by
  decide +kernel

theorem props13_263 : (graphEndpointDecision (level13.getD 263 dflt) && connCheck (level13.getD 263 dflt) &&
    !graphPlanarDecision (level13.getD 263 dflt)) = true := by
  decide +kernel

theorem props13_264 : (graphEndpointDecision (level13.getD 264 dflt) && connCheck (level13.getD 264 dflt) &&
    !graphPlanarDecision (level13.getD 264 dflt)) = true := by
  decide +kernel

theorem props13_265 : (graphEndpointDecision (level13.getD 265 dflt) && connCheck (level13.getD 265 dflt) &&
    !graphPlanarDecision (level13.getD 265 dflt)) = true := by
  decide +kernel

theorem props13_266 : (graphEndpointDecision (level13.getD 266 dflt) && connCheck (level13.getD 266 dflt) &&
    !graphPlanarDecision (level13.getD 266 dflt)) = true := by
  decide +kernel

theorem props13_267 : (graphEndpointDecision (level13.getD 267 dflt) && connCheck (level13.getD 267 dflt) &&
    !graphPlanarDecision (level13.getD 267 dflt)) = true := by
  decide +kernel

theorem props13_268 : (graphEndpointDecision (level13.getD 268 dflt) && connCheck (level13.getD 268 dflt) &&
    !graphPlanarDecision (level13.getD 268 dflt)) = true := by
  decide +kernel

theorem props13_269 : (graphEndpointDecision (level13.getD 269 dflt) && connCheck (level13.getD 269 dflt) &&
    !graphPlanarDecision (level13.getD 269 dflt)) = true := by
  decide +kernel

theorem props13_chunk26 : ∀ i ∈ List.range' 260 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 260 ∨ i = 261 ∨ i = 262 ∨ i = 263 ∨ i = 264 ∨ i = 265 ∨ i = 266 ∨ i = 267 ∨ i = 268 ∨ i = 269 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_260, props13_261, props13_262, props13_263, props13_264, props13_265, props13_266, props13_267, props13_268, props13_269]

end SymPlGH.Paper.Census
