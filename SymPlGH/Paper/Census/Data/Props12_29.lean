module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props12_290 : (graphEndpointDecision (level12.getD 290 dflt) && connCheck (level12.getD 290 dflt) &&
    !graphPlanarDecision (level12.getD 290 dflt)) = true := by
  decide +kernel

theorem props12_291 : (graphEndpointDecision (level12.getD 291 dflt) && connCheck (level12.getD 291 dflt) &&
    !graphPlanarDecision (level12.getD 291 dflt)) = true := by
  decide +kernel

theorem props12_292 : (graphEndpointDecision (level12.getD 292 dflt) && connCheck (level12.getD 292 dflt) &&
    !graphPlanarDecision (level12.getD 292 dflt)) = true := by
  decide +kernel

theorem props12_293 : (graphEndpointDecision (level12.getD 293 dflt) && connCheck (level12.getD 293 dflt) &&
    !graphPlanarDecision (level12.getD 293 dflt)) = true := by
  decide +kernel

theorem props12_294 : (graphEndpointDecision (level12.getD 294 dflt) && connCheck (level12.getD 294 dflt) &&
    !graphPlanarDecision (level12.getD 294 dflt)) = true := by
  decide +kernel

theorem props12_295 : (graphEndpointDecision (level12.getD 295 dflt) && connCheck (level12.getD 295 dflt) &&
    !graphPlanarDecision (level12.getD 295 dflt)) = true := by
  decide +kernel

theorem props12_296 : (graphEndpointDecision (level12.getD 296 dflt) && connCheck (level12.getD 296 dflt) &&
    !graphPlanarDecision (level12.getD 296 dflt)) = true := by
  decide +kernel

theorem props12_297 : (graphEndpointDecision (level12.getD 297 dflt) && connCheck (level12.getD 297 dflt) &&
    !graphPlanarDecision (level12.getD 297 dflt)) = true := by
  decide +kernel

theorem props12_298 : (graphEndpointDecision (level12.getD 298 dflt) && connCheck (level12.getD 298 dflt) &&
    !graphPlanarDecision (level12.getD 298 dflt)) = true := by
  decide +kernel

theorem props12_299 : (graphEndpointDecision (level12.getD 299 dflt) && connCheck (level12.getD 299 dflt) &&
    !graphPlanarDecision (level12.getD 299 dflt)) = true := by
  decide +kernel

theorem props12_chunk29 : ∀ i ∈ List.range' 290 10, (graphEndpointDecision (level12.getD i dflt) && connCheck (level12.getD i dflt) &&
    !graphPlanarDecision (level12.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 290 ∨ i = 291 ∨ i = 292 ∨ i = 293 ∨ i = 294 ∨ i = 295 ∨ i = 296 ∨ i = 297 ∨ i = 298 ∨ i = 299 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props12_290, props12_291, props12_292, props12_293, props12_294, props12_295, props12_296, props12_297, props12_298, props12_299]

end SymPlGH.Paper.Census
