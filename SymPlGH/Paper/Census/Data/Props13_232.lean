module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_2320 : (graphEndpointDecision (level13.getD 2320 dflt) && connCheck (level13.getD 2320 dflt) &&
    !graphPlanarDecision (level13.getD 2320 dflt)) = true := by
  decide +kernel

theorem props13_2321 : (graphEndpointDecision (level13.getD 2321 dflt) && connCheck (level13.getD 2321 dflt) &&
    !graphPlanarDecision (level13.getD 2321 dflt)) = true := by
  decide +kernel

theorem props13_2322 : (graphEndpointDecision (level13.getD 2322 dflt) && connCheck (level13.getD 2322 dflt) &&
    !graphPlanarDecision (level13.getD 2322 dflt)) = true := by
  decide +kernel

theorem props13_2323 : (graphEndpointDecision (level13.getD 2323 dflt) && connCheck (level13.getD 2323 dflt) &&
    !graphPlanarDecision (level13.getD 2323 dflt)) = true := by
  decide +kernel

theorem props13_2324 : (graphEndpointDecision (level13.getD 2324 dflt) && connCheck (level13.getD 2324 dflt) &&
    !graphPlanarDecision (level13.getD 2324 dflt)) = true := by
  decide +kernel

theorem props13_2325 : (graphEndpointDecision (level13.getD 2325 dflt) && connCheck (level13.getD 2325 dflt) &&
    !graphPlanarDecision (level13.getD 2325 dflt)) = true := by
  decide +kernel

theorem props13_2326 : (graphEndpointDecision (level13.getD 2326 dflt) && connCheck (level13.getD 2326 dflt) &&
    !graphPlanarDecision (level13.getD 2326 dflt)) = true := by
  decide +kernel

theorem props13_2327 : (graphEndpointDecision (level13.getD 2327 dflt) && connCheck (level13.getD 2327 dflt) &&
    !graphPlanarDecision (level13.getD 2327 dflt)) = true := by
  decide +kernel

theorem props13_2328 : (graphEndpointDecision (level13.getD 2328 dflt) && connCheck (level13.getD 2328 dflt) &&
    !graphPlanarDecision (level13.getD 2328 dflt)) = true := by
  decide +kernel

theorem props13_2329 : (graphEndpointDecision (level13.getD 2329 dflt) && connCheck (level13.getD 2329 dflt) &&
    !graphPlanarDecision (level13.getD 2329 dflt)) = true := by
  decide +kernel

theorem props13_chunk232 : ∀ i ∈ List.range' 2320 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 2320 ∨ i = 2321 ∨ i = 2322 ∨ i = 2323 ∨ i = 2324 ∨ i = 2325 ∨ i = 2326 ∨ i = 2327 ∨ i = 2328 ∨ i = 2329 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_2320, props13_2321, props13_2322, props13_2323, props13_2324, props13_2325, props13_2326, props13_2327, props13_2328, props13_2329]

end SymPlGH.Paper.Census
