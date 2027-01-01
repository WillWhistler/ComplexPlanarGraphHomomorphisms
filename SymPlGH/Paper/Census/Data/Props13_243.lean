module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_2430 : (graphEndpointDecision (level13.getD 2430 dflt) && connCheck (level13.getD 2430 dflt) &&
    !graphPlanarDecision (level13.getD 2430 dflt)) = true := by
  decide +kernel

theorem props13_2431 : (graphEndpointDecision (level13.getD 2431 dflt) && connCheck (level13.getD 2431 dflt) &&
    !graphPlanarDecision (level13.getD 2431 dflt)) = true := by
  decide +kernel

theorem props13_2432 : (graphEndpointDecision (level13.getD 2432 dflt) && connCheck (level13.getD 2432 dflt) &&
    !graphPlanarDecision (level13.getD 2432 dflt)) = true := by
  decide +kernel

theorem props13_2433 : (graphEndpointDecision (level13.getD 2433 dflt) && connCheck (level13.getD 2433 dflt) &&
    !graphPlanarDecision (level13.getD 2433 dflt)) = true := by
  decide +kernel

theorem props13_2434 : (graphEndpointDecision (level13.getD 2434 dflt) && connCheck (level13.getD 2434 dflt) &&
    !graphPlanarDecision (level13.getD 2434 dflt)) = true := by
  decide +kernel

theorem props13_2435 : (graphEndpointDecision (level13.getD 2435 dflt) && connCheck (level13.getD 2435 dflt) &&
    !graphPlanarDecision (level13.getD 2435 dflt)) = true := by
  decide +kernel

theorem props13_2436 : (graphEndpointDecision (level13.getD 2436 dflt) && connCheck (level13.getD 2436 dflt) &&
    !graphPlanarDecision (level13.getD 2436 dflt)) = true := by
  decide +kernel

theorem props13_2437 : (graphEndpointDecision (level13.getD 2437 dflt) && connCheck (level13.getD 2437 dflt) &&
    !graphPlanarDecision (level13.getD 2437 dflt)) = true := by
  decide +kernel

theorem props13_2438 : (graphEndpointDecision (level13.getD 2438 dflt) && connCheck (level13.getD 2438 dflt) &&
    !graphPlanarDecision (level13.getD 2438 dflt)) = true := by
  decide +kernel

theorem props13_2439 : (graphEndpointDecision (level13.getD 2439 dflt) && connCheck (level13.getD 2439 dflt) &&
    !graphPlanarDecision (level13.getD 2439 dflt)) = true := by
  decide +kernel

theorem props13_chunk243 : ∀ i ∈ List.range' 2430 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 2430 ∨ i = 2431 ∨ i = 2432 ∨ i = 2433 ∨ i = 2434 ∨ i = 2435 ∨ i = 2436 ∨ i = 2437 ∨ i = 2438 ∨ i = 2439 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_2430, props13_2431, props13_2432, props13_2433, props13_2434, props13_2435, props13_2436, props13_2437, props13_2438, props13_2439]

end SymPlGH.Paper.Census
