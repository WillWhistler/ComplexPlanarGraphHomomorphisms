module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_1320 : (graphEndpointDecision (level13.getD 1320 dflt) && connCheck (level13.getD 1320 dflt) &&
    !graphPlanarDecision (level13.getD 1320 dflt)) = true := by
  decide +kernel

theorem props13_1321 : (graphEndpointDecision (level13.getD 1321 dflt) && connCheck (level13.getD 1321 dflt) &&
    !graphPlanarDecision (level13.getD 1321 dflt)) = true := by
  decide +kernel

theorem props13_1322 : (graphEndpointDecision (level13.getD 1322 dflt) && connCheck (level13.getD 1322 dflt) &&
    !graphPlanarDecision (level13.getD 1322 dflt)) = true := by
  decide +kernel

theorem props13_1323 : (graphEndpointDecision (level13.getD 1323 dflt) && connCheck (level13.getD 1323 dflt) &&
    !graphPlanarDecision (level13.getD 1323 dflt)) = true := by
  decide +kernel

theorem props13_1324 : (graphEndpointDecision (level13.getD 1324 dflt) && connCheck (level13.getD 1324 dflt) &&
    !graphPlanarDecision (level13.getD 1324 dflt)) = true := by
  decide +kernel

theorem props13_1325 : (graphEndpointDecision (level13.getD 1325 dflt) && connCheck (level13.getD 1325 dflt) &&
    !graphPlanarDecision (level13.getD 1325 dflt)) = true := by
  decide +kernel

theorem props13_1326 : (graphEndpointDecision (level13.getD 1326 dflt) && connCheck (level13.getD 1326 dflt) &&
    !graphPlanarDecision (level13.getD 1326 dflt)) = true := by
  decide +kernel

theorem props13_1327 : (graphEndpointDecision (level13.getD 1327 dflt) && connCheck (level13.getD 1327 dflt) &&
    !graphPlanarDecision (level13.getD 1327 dflt)) = true := by
  decide +kernel

theorem props13_1328 : (graphEndpointDecision (level13.getD 1328 dflt) && connCheck (level13.getD 1328 dflt) &&
    !graphPlanarDecision (level13.getD 1328 dflt)) = true := by
  decide +kernel

theorem props13_1329 : (graphEndpointDecision (level13.getD 1329 dflt) && connCheck (level13.getD 1329 dflt) &&
    !graphPlanarDecision (level13.getD 1329 dflt)) = true := by
  decide +kernel

theorem props13_chunk132 : ∀ i ∈ List.range' 1320 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 1320 ∨ i = 1321 ∨ i = 1322 ∨ i = 1323 ∨ i = 1324 ∨ i = 1325 ∨ i = 1326 ∨ i = 1327 ∨ i = 1328 ∨ i = 1329 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_1320, props13_1321, props13_1322, props13_1323, props13_1324, props13_1325, props13_1326, props13_1327, props13_1328, props13_1329]

end SymPlGH.Paper.Census
