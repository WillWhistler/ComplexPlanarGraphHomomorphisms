module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_300 : (graphEndpointDecision (level13.getD 300 dflt) && connCheck (level13.getD 300 dflt) &&
    !graphPlanarDecision (level13.getD 300 dflt)) = true := by
  decide +kernel

theorem props13_301 : (graphEndpointDecision (level13.getD 301 dflt) && connCheck (level13.getD 301 dflt) &&
    !graphPlanarDecision (level13.getD 301 dflt)) = true := by
  decide +kernel

theorem props13_302 : (graphEndpointDecision (level13.getD 302 dflt) && connCheck (level13.getD 302 dflt) &&
    !graphPlanarDecision (level13.getD 302 dflt)) = true := by
  decide +kernel

theorem props13_303 : (graphEndpointDecision (level13.getD 303 dflt) && connCheck (level13.getD 303 dflt) &&
    !graphPlanarDecision (level13.getD 303 dflt)) = true := by
  decide +kernel

theorem props13_304 : (graphEndpointDecision (level13.getD 304 dflt) && connCheck (level13.getD 304 dflt) &&
    !graphPlanarDecision (level13.getD 304 dflt)) = true := by
  decide +kernel

theorem props13_305 : (graphEndpointDecision (level13.getD 305 dflt) && connCheck (level13.getD 305 dflt) &&
    !graphPlanarDecision (level13.getD 305 dflt)) = true := by
  decide +kernel

theorem props13_306 : (graphEndpointDecision (level13.getD 306 dflt) && connCheck (level13.getD 306 dflt) &&
    !graphPlanarDecision (level13.getD 306 dflt)) = true := by
  decide +kernel

theorem props13_307 : (graphEndpointDecision (level13.getD 307 dflt) && connCheck (level13.getD 307 dflt) &&
    !graphPlanarDecision (level13.getD 307 dflt)) = true := by
  decide +kernel

theorem props13_308 : (graphEndpointDecision (level13.getD 308 dflt) && connCheck (level13.getD 308 dflt) &&
    !graphPlanarDecision (level13.getD 308 dflt)) = true := by
  decide +kernel

theorem props13_309 : (graphEndpointDecision (level13.getD 309 dflt) && connCheck (level13.getD 309 dflt) &&
    !graphPlanarDecision (level13.getD 309 dflt)) = true := by
  decide +kernel

theorem props13_chunk30 : ∀ i ∈ List.range' 300 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 300 ∨ i = 301 ∨ i = 302 ∨ i = 303 ∨ i = 304 ∨ i = 305 ∨ i = 306 ∨ i = 307 ∨ i = 308 ∨ i = 309 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_300, props13_301, props13_302, props13_303, props13_304, props13_305, props13_306, props13_307, props13_308, props13_309]

end SymPlGH.Paper.Census
