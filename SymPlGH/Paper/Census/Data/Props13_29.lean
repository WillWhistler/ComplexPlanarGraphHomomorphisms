module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_290 : (graphEndpointDecision (level13.getD 290 dflt) && connCheck (level13.getD 290 dflt) &&
    !graphPlanarDecision (level13.getD 290 dflt)) = true := by
  decide +kernel

theorem props13_291 : (graphEndpointDecision (level13.getD 291 dflt) && connCheck (level13.getD 291 dflt) &&
    !graphPlanarDecision (level13.getD 291 dflt)) = true := by
  decide +kernel

theorem props13_292 : (graphEndpointDecision (level13.getD 292 dflt) && connCheck (level13.getD 292 dflt) &&
    !graphPlanarDecision (level13.getD 292 dflt)) = true := by
  decide +kernel

theorem props13_293 : (graphEndpointDecision (level13.getD 293 dflt) && connCheck (level13.getD 293 dflt) &&
    !graphPlanarDecision (level13.getD 293 dflt)) = true := by
  decide +kernel

theorem props13_294 : (graphEndpointDecision (level13.getD 294 dflt) && connCheck (level13.getD 294 dflt) &&
    !graphPlanarDecision (level13.getD 294 dflt)) = true := by
  decide +kernel

theorem props13_295 : (graphEndpointDecision (level13.getD 295 dflt) && connCheck (level13.getD 295 dflt) &&
    !graphPlanarDecision (level13.getD 295 dflt)) = true := by
  decide +kernel

theorem props13_296 : (graphEndpointDecision (level13.getD 296 dflt) && connCheck (level13.getD 296 dflt) &&
    !graphPlanarDecision (level13.getD 296 dflt)) = true := by
  decide +kernel

theorem props13_297 : (graphEndpointDecision (level13.getD 297 dflt) && connCheck (level13.getD 297 dflt) &&
    !graphPlanarDecision (level13.getD 297 dflt)) = true := by
  decide +kernel

theorem props13_298 : (graphEndpointDecision (level13.getD 298 dflt) && connCheck (level13.getD 298 dflt) &&
    !graphPlanarDecision (level13.getD 298 dflt)) = true := by
  decide +kernel

theorem props13_299 : (graphEndpointDecision (level13.getD 299 dflt) && connCheck (level13.getD 299 dflt) &&
    !graphPlanarDecision (level13.getD 299 dflt)) = true := by
  decide +kernel

theorem props13_chunk29 : ∀ i ∈ List.range' 290 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 290 ∨ i = 291 ∨ i = 292 ∨ i = 293 ∨ i = 294 ∨ i = 295 ∨ i = 296 ∨ i = 297 ∨ i = 298 ∨ i = 299 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_290, props13_291, props13_292, props13_293, props13_294, props13_295, props13_296, props13_297, props13_298, props13_299]

end SymPlGH.Paper.Census
