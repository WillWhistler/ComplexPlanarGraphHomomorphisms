module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_2300 : (graphEndpointDecision (level13.getD 2300 dflt) && connCheck (level13.getD 2300 dflt) &&
    !graphPlanarDecision (level13.getD 2300 dflt)) = true := by
  decide +kernel

theorem props13_2301 : (graphEndpointDecision (level13.getD 2301 dflt) && connCheck (level13.getD 2301 dflt) &&
    !graphPlanarDecision (level13.getD 2301 dflt)) = true := by
  decide +kernel

theorem props13_2302 : (graphEndpointDecision (level13.getD 2302 dflt) && connCheck (level13.getD 2302 dflt) &&
    !graphPlanarDecision (level13.getD 2302 dflt)) = true := by
  decide +kernel

theorem props13_2303 : (graphEndpointDecision (level13.getD 2303 dflt) && connCheck (level13.getD 2303 dflt) &&
    !graphPlanarDecision (level13.getD 2303 dflt)) = true := by
  decide +kernel

theorem props13_2304 : (graphEndpointDecision (level13.getD 2304 dflt) && connCheck (level13.getD 2304 dflt) &&
    !graphPlanarDecision (level13.getD 2304 dflt)) = true := by
  decide +kernel

theorem props13_2305 : (graphEndpointDecision (level13.getD 2305 dflt) && connCheck (level13.getD 2305 dflt) &&
    !graphPlanarDecision (level13.getD 2305 dflt)) = true := by
  decide +kernel

theorem props13_2306 : (graphEndpointDecision (level13.getD 2306 dflt) && connCheck (level13.getD 2306 dflt) &&
    !graphPlanarDecision (level13.getD 2306 dflt)) = true := by
  decide +kernel

theorem props13_2307 : (graphEndpointDecision (level13.getD 2307 dflt) && connCheck (level13.getD 2307 dflt) &&
    !graphPlanarDecision (level13.getD 2307 dflt)) = true := by
  decide +kernel

theorem props13_2308 : (graphEndpointDecision (level13.getD 2308 dflt) && connCheck (level13.getD 2308 dflt) &&
    !graphPlanarDecision (level13.getD 2308 dflt)) = true := by
  decide +kernel

theorem props13_2309 : (graphEndpointDecision (level13.getD 2309 dflt) && connCheck (level13.getD 2309 dflt) &&
    !graphPlanarDecision (level13.getD 2309 dflt)) = true := by
  decide +kernel

theorem props13_chunk230 : ∀ i ∈ List.range' 2300 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 2300 ∨ i = 2301 ∨ i = 2302 ∨ i = 2303 ∨ i = 2304 ∨ i = 2305 ∨ i = 2306 ∨ i = 2307 ∨ i = 2308 ∨ i = 2309 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_2300, props13_2301, props13_2302, props13_2303, props13_2304, props13_2305, props13_2306, props13_2307, props13_2308, props13_2309]

end SymPlGH.Paper.Census
