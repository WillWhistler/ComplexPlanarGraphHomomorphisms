module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_4290 : (graphEndpointDecision (level13.getD 4290 dflt) && connCheck (level13.getD 4290 dflt) &&
    !graphPlanarDecision (level13.getD 4290 dflt)) = true := by
  decide +kernel

theorem props13_4291 : (graphEndpointDecision (level13.getD 4291 dflt) && connCheck (level13.getD 4291 dflt) &&
    !graphPlanarDecision (level13.getD 4291 dflt)) = true := by
  decide +kernel

theorem props13_4292 : (graphEndpointDecision (level13.getD 4292 dflt) && connCheck (level13.getD 4292 dflt) &&
    !graphPlanarDecision (level13.getD 4292 dflt)) = true := by
  decide +kernel

theorem props13_4293 : (graphEndpointDecision (level13.getD 4293 dflt) && connCheck (level13.getD 4293 dflt) &&
    !graphPlanarDecision (level13.getD 4293 dflt)) = true := by
  decide +kernel

theorem props13_4294 : (graphEndpointDecision (level13.getD 4294 dflt) && connCheck (level13.getD 4294 dflt) &&
    !graphPlanarDecision (level13.getD 4294 dflt)) = true := by
  decide +kernel

theorem props13_4295 : (graphEndpointDecision (level13.getD 4295 dflt) && connCheck (level13.getD 4295 dflt) &&
    !graphPlanarDecision (level13.getD 4295 dflt)) = true := by
  decide +kernel

theorem props13_4296 : (graphEndpointDecision (level13.getD 4296 dflt) && connCheck (level13.getD 4296 dflt) &&
    !graphPlanarDecision (level13.getD 4296 dflt)) = true := by
  decide +kernel

theorem props13_4297 : (graphEndpointDecision (level13.getD 4297 dflt) && connCheck (level13.getD 4297 dflt) &&
    !graphPlanarDecision (level13.getD 4297 dflt)) = true := by
  decide +kernel

theorem props13_4298 : (graphEndpointDecision (level13.getD 4298 dflt) && connCheck (level13.getD 4298 dflt) &&
    !graphPlanarDecision (level13.getD 4298 dflt)) = true := by
  decide +kernel

theorem props13_4299 : (graphEndpointDecision (level13.getD 4299 dflt) && connCheck (level13.getD 4299 dflt) &&
    !graphPlanarDecision (level13.getD 4299 dflt)) = true := by
  decide +kernel

theorem props13_chunk429 : ∀ i ∈ List.range' 4290 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 4290 ∨ i = 4291 ∨ i = 4292 ∨ i = 4293 ∨ i = 4294 ∨ i = 4295 ∨ i = 4296 ∨ i = 4297 ∨ i = 4298 ∨ i = 4299 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_4290, props13_4291, props13_4292, props13_4293, props13_4294, props13_4295, props13_4296, props13_4297, props13_4298, props13_4299]

end SymPlGH.Paper.Census
