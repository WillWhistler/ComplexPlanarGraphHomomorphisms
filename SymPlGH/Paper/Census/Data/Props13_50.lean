module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_500 : (graphEndpointDecision (level13.getD 500 dflt) && connCheck (level13.getD 500 dflt) &&
    !graphPlanarDecision (level13.getD 500 dflt)) = true := by
  decide +kernel

theorem props13_501 : (graphEndpointDecision (level13.getD 501 dflt) && connCheck (level13.getD 501 dflt) &&
    !graphPlanarDecision (level13.getD 501 dflt)) = true := by
  decide +kernel

theorem props13_502 : (graphEndpointDecision (level13.getD 502 dflt) && connCheck (level13.getD 502 dflt) &&
    !graphPlanarDecision (level13.getD 502 dflt)) = true := by
  decide +kernel

theorem props13_503 : (graphEndpointDecision (level13.getD 503 dflt) && connCheck (level13.getD 503 dflt) &&
    !graphPlanarDecision (level13.getD 503 dflt)) = true := by
  decide +kernel

theorem props13_504 : (graphEndpointDecision (level13.getD 504 dflt) && connCheck (level13.getD 504 dflt) &&
    !graphPlanarDecision (level13.getD 504 dflt)) = true := by
  decide +kernel

theorem props13_505 : (graphEndpointDecision (level13.getD 505 dflt) && connCheck (level13.getD 505 dflt) &&
    !graphPlanarDecision (level13.getD 505 dflt)) = true := by
  decide +kernel

theorem props13_506 : (graphEndpointDecision (level13.getD 506 dflt) && connCheck (level13.getD 506 dflt) &&
    !graphPlanarDecision (level13.getD 506 dflt)) = true := by
  decide +kernel

theorem props13_507 : (graphEndpointDecision (level13.getD 507 dflt) && connCheck (level13.getD 507 dflt) &&
    !graphPlanarDecision (level13.getD 507 dflt)) = true := by
  decide +kernel

theorem props13_508 : (graphEndpointDecision (level13.getD 508 dflt) && connCheck (level13.getD 508 dflt) &&
    !graphPlanarDecision (level13.getD 508 dflt)) = true := by
  decide +kernel

theorem props13_509 : (graphEndpointDecision (level13.getD 509 dflt) && connCheck (level13.getD 509 dflt) &&
    !graphPlanarDecision (level13.getD 509 dflt)) = true := by
  decide +kernel

theorem props13_chunk50 : ∀ i ∈ List.range' 500 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 500 ∨ i = 501 ∨ i = 502 ∨ i = 503 ∨ i = 504 ∨ i = 505 ∨ i = 506 ∨ i = 507 ∨ i = 508 ∨ i = 509 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_500, props13_501, props13_502, props13_503, props13_504, props13_505, props13_506, props13_507, props13_508, props13_509]

end SymPlGH.Paper.Census
