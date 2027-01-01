module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_2410 : (graphEndpointDecision (level13.getD 2410 dflt) && connCheck (level13.getD 2410 dflt) &&
    !graphPlanarDecision (level13.getD 2410 dflt)) = true := by
  decide +kernel

theorem props13_2411 : (graphEndpointDecision (level13.getD 2411 dflt) && connCheck (level13.getD 2411 dflt) &&
    !graphPlanarDecision (level13.getD 2411 dflt)) = true := by
  decide +kernel

theorem props13_2412 : (graphEndpointDecision (level13.getD 2412 dflt) && connCheck (level13.getD 2412 dflt) &&
    !graphPlanarDecision (level13.getD 2412 dflt)) = true := by
  decide +kernel

theorem props13_2413 : (graphEndpointDecision (level13.getD 2413 dflt) && connCheck (level13.getD 2413 dflt) &&
    !graphPlanarDecision (level13.getD 2413 dflt)) = true := by
  decide +kernel

theorem props13_2414 : (graphEndpointDecision (level13.getD 2414 dflt) && connCheck (level13.getD 2414 dflt) &&
    !graphPlanarDecision (level13.getD 2414 dflt)) = true := by
  decide +kernel

theorem props13_2415 : (graphEndpointDecision (level13.getD 2415 dflt) && connCheck (level13.getD 2415 dflt) &&
    !graphPlanarDecision (level13.getD 2415 dflt)) = true := by
  decide +kernel

theorem props13_2416 : (graphEndpointDecision (level13.getD 2416 dflt) && connCheck (level13.getD 2416 dflt) &&
    !graphPlanarDecision (level13.getD 2416 dflt)) = true := by
  decide +kernel

theorem props13_2417 : (graphEndpointDecision (level13.getD 2417 dflt) && connCheck (level13.getD 2417 dflt) &&
    !graphPlanarDecision (level13.getD 2417 dflt)) = true := by
  decide +kernel

theorem props13_2418 : (graphEndpointDecision (level13.getD 2418 dflt) && connCheck (level13.getD 2418 dflt) &&
    !graphPlanarDecision (level13.getD 2418 dflt)) = true := by
  decide +kernel

theorem props13_2419 : (graphEndpointDecision (level13.getD 2419 dflt) && connCheck (level13.getD 2419 dflt) &&
    !graphPlanarDecision (level13.getD 2419 dflt)) = true := by
  decide +kernel

theorem props13_chunk241 : ∀ i ∈ List.range' 2410 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 2410 ∨ i = 2411 ∨ i = 2412 ∨ i = 2413 ∨ i = 2414 ∨ i = 2415 ∨ i = 2416 ∨ i = 2417 ∨ i = 2418 ∨ i = 2419 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_2410, props13_2411, props13_2412, props13_2413, props13_2414, props13_2415, props13_2416, props13_2417, props13_2418, props13_2419]

end SymPlGH.Paper.Census
