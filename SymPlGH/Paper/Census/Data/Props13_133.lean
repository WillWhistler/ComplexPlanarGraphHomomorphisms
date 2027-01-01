module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_1330 : (graphEndpointDecision (level13.getD 1330 dflt) && connCheck (level13.getD 1330 dflt) &&
    !graphPlanarDecision (level13.getD 1330 dflt)) = true := by
  decide +kernel

theorem props13_1331 : (graphEndpointDecision (level13.getD 1331 dflt) && connCheck (level13.getD 1331 dflt) &&
    !graphPlanarDecision (level13.getD 1331 dflt)) = true := by
  decide +kernel

theorem props13_1332 : (graphEndpointDecision (level13.getD 1332 dflt) && connCheck (level13.getD 1332 dflt) &&
    !graphPlanarDecision (level13.getD 1332 dflt)) = true := by
  decide +kernel

theorem props13_1333 : (graphEndpointDecision (level13.getD 1333 dflt) && connCheck (level13.getD 1333 dflt) &&
    !graphPlanarDecision (level13.getD 1333 dflt)) = true := by
  decide +kernel

theorem props13_1334 : (graphEndpointDecision (level13.getD 1334 dflt) && connCheck (level13.getD 1334 dflt) &&
    !graphPlanarDecision (level13.getD 1334 dflt)) = true := by
  decide +kernel

theorem props13_1335 : (graphEndpointDecision (level13.getD 1335 dflt) && connCheck (level13.getD 1335 dflt) &&
    !graphPlanarDecision (level13.getD 1335 dflt)) = true := by
  decide +kernel

theorem props13_1336 : (graphEndpointDecision (level13.getD 1336 dflt) && connCheck (level13.getD 1336 dflt) &&
    !graphPlanarDecision (level13.getD 1336 dflt)) = true := by
  decide +kernel

theorem props13_1337 : (graphEndpointDecision (level13.getD 1337 dflt) && connCheck (level13.getD 1337 dflt) &&
    !graphPlanarDecision (level13.getD 1337 dflt)) = true := by
  decide +kernel

theorem props13_1338 : (graphEndpointDecision (level13.getD 1338 dflt) && connCheck (level13.getD 1338 dflt) &&
    !graphPlanarDecision (level13.getD 1338 dflt)) = true := by
  decide +kernel

theorem props13_1339 : (graphEndpointDecision (level13.getD 1339 dflt) && connCheck (level13.getD 1339 dflt) &&
    !graphPlanarDecision (level13.getD 1339 dflt)) = true := by
  decide +kernel

theorem props13_chunk133 : ∀ i ∈ List.range' 1330 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 1330 ∨ i = 1331 ∨ i = 1332 ∨ i = 1333 ∨ i = 1334 ∨ i = 1335 ∨ i = 1336 ∨ i = 1337 ∨ i = 1338 ∨ i = 1339 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_1330, props13_1331, props13_1332, props13_1333, props13_1334, props13_1335, props13_1336, props13_1337, props13_1338, props13_1339]

end SymPlGH.Paper.Census
