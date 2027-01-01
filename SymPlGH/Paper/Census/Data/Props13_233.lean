module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_2330 : (graphEndpointDecision (level13.getD 2330 dflt) && connCheck (level13.getD 2330 dflt) &&
    !graphPlanarDecision (level13.getD 2330 dflt)) = true := by
  decide +kernel

theorem props13_2331 : (graphEndpointDecision (level13.getD 2331 dflt) && connCheck (level13.getD 2331 dflt) &&
    !graphPlanarDecision (level13.getD 2331 dflt)) = true := by
  decide +kernel

theorem props13_2332 : (graphEndpointDecision (level13.getD 2332 dflt) && connCheck (level13.getD 2332 dflt) &&
    !graphPlanarDecision (level13.getD 2332 dflt)) = true := by
  decide +kernel

theorem props13_2333 : (graphEndpointDecision (level13.getD 2333 dflt) && connCheck (level13.getD 2333 dflt) &&
    !graphPlanarDecision (level13.getD 2333 dflt)) = true := by
  decide +kernel

theorem props13_2334 : (graphEndpointDecision (level13.getD 2334 dflt) && connCheck (level13.getD 2334 dflt) &&
    !graphPlanarDecision (level13.getD 2334 dflt)) = true := by
  decide +kernel

theorem props13_2335 : (graphEndpointDecision (level13.getD 2335 dflt) && connCheck (level13.getD 2335 dflt) &&
    !graphPlanarDecision (level13.getD 2335 dflt)) = true := by
  decide +kernel

theorem props13_2336 : (graphEndpointDecision (level13.getD 2336 dflt) && connCheck (level13.getD 2336 dflt) &&
    !graphPlanarDecision (level13.getD 2336 dflt)) = true := by
  decide +kernel

theorem props13_2337 : (graphEndpointDecision (level13.getD 2337 dflt) && connCheck (level13.getD 2337 dflt) &&
    !graphPlanarDecision (level13.getD 2337 dflt)) = true := by
  decide +kernel

theorem props13_2338 : (graphEndpointDecision (level13.getD 2338 dflt) && connCheck (level13.getD 2338 dflt) &&
    !graphPlanarDecision (level13.getD 2338 dflt)) = true := by
  decide +kernel

theorem props13_2339 : (graphEndpointDecision (level13.getD 2339 dflt) && connCheck (level13.getD 2339 dflt) &&
    !graphPlanarDecision (level13.getD 2339 dflt)) = true := by
  decide +kernel

theorem props13_chunk233 : ∀ i ∈ List.range' 2330 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 2330 ∨ i = 2331 ∨ i = 2332 ∨ i = 2333 ∨ i = 2334 ∨ i = 2335 ∨ i = 2336 ∨ i = 2337 ∨ i = 2338 ∨ i = 2339 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_2330, props13_2331, props13_2332, props13_2333, props13_2334, props13_2335, props13_2336, props13_2337, props13_2338, props13_2339]

end SymPlGH.Paper.Census
