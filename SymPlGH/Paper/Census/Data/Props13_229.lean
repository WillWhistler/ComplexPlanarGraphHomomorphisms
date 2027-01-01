module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_2290 : (graphEndpointDecision (level13.getD 2290 dflt) && connCheck (level13.getD 2290 dflt) &&
    !graphPlanarDecision (level13.getD 2290 dflt)) = true := by
  decide +kernel

theorem props13_2291 : (graphEndpointDecision (level13.getD 2291 dflt) && connCheck (level13.getD 2291 dflt) &&
    !graphPlanarDecision (level13.getD 2291 dflt)) = true := by
  decide +kernel

theorem props13_2292 : (graphEndpointDecision (level13.getD 2292 dflt) && connCheck (level13.getD 2292 dflt) &&
    !graphPlanarDecision (level13.getD 2292 dflt)) = true := by
  decide +kernel

theorem props13_2293 : (graphEndpointDecision (level13.getD 2293 dflt) && connCheck (level13.getD 2293 dflt) &&
    !graphPlanarDecision (level13.getD 2293 dflt)) = true := by
  decide +kernel

theorem props13_2294 : (graphEndpointDecision (level13.getD 2294 dflt) && connCheck (level13.getD 2294 dflt) &&
    !graphPlanarDecision (level13.getD 2294 dflt)) = true := by
  decide +kernel

theorem props13_2295 : (graphEndpointDecision (level13.getD 2295 dflt) && connCheck (level13.getD 2295 dflt) &&
    !graphPlanarDecision (level13.getD 2295 dflt)) = true := by
  decide +kernel

theorem props13_2296 : (graphEndpointDecision (level13.getD 2296 dflt) && connCheck (level13.getD 2296 dflt) &&
    !graphPlanarDecision (level13.getD 2296 dflt)) = true := by
  decide +kernel

theorem props13_2297 : (graphEndpointDecision (level13.getD 2297 dflt) && connCheck (level13.getD 2297 dflt) &&
    !graphPlanarDecision (level13.getD 2297 dflt)) = true := by
  decide +kernel

theorem props13_2298 : (graphEndpointDecision (level13.getD 2298 dflt) && connCheck (level13.getD 2298 dflt) &&
    !graphPlanarDecision (level13.getD 2298 dflt)) = true := by
  decide +kernel

theorem props13_2299 : (graphEndpointDecision (level13.getD 2299 dflt) && connCheck (level13.getD 2299 dflt) &&
    !graphPlanarDecision (level13.getD 2299 dflt)) = true := by
  decide +kernel

theorem props13_chunk229 : ∀ i ∈ List.range' 2290 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 2290 ∨ i = 2291 ∨ i = 2292 ∨ i = 2293 ∨ i = 2294 ∨ i = 2295 ∨ i = 2296 ∨ i = 2297 ∨ i = 2298 ∨ i = 2299 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_2290, props13_2291, props13_2292, props13_2293, props13_2294, props13_2295, props13_2296, props13_2297, props13_2298, props13_2299]

end SymPlGH.Paper.Census
