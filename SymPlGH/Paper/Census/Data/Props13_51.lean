module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_510 : (graphEndpointDecision (level13.getD 510 dflt) && connCheck (level13.getD 510 dflt) &&
    !graphPlanarDecision (level13.getD 510 dflt)) = true := by
  decide +kernel

theorem props13_511 : (graphEndpointDecision (level13.getD 511 dflt) && connCheck (level13.getD 511 dflt) &&
    !graphPlanarDecision (level13.getD 511 dflt)) = true := by
  decide +kernel

theorem props13_512 : (graphEndpointDecision (level13.getD 512 dflt) && connCheck (level13.getD 512 dflt) &&
    !graphPlanarDecision (level13.getD 512 dflt)) = true := by
  decide +kernel

theorem props13_513 : (graphEndpointDecision (level13.getD 513 dflt) && connCheck (level13.getD 513 dflt) &&
    !graphPlanarDecision (level13.getD 513 dflt)) = true := by
  decide +kernel

theorem props13_514 : (graphEndpointDecision (level13.getD 514 dflt) && connCheck (level13.getD 514 dflt) &&
    !graphPlanarDecision (level13.getD 514 dflt)) = true := by
  decide +kernel

theorem props13_515 : (graphEndpointDecision (level13.getD 515 dflt) && connCheck (level13.getD 515 dflt) &&
    !graphPlanarDecision (level13.getD 515 dflt)) = true := by
  decide +kernel

theorem props13_516 : (graphEndpointDecision (level13.getD 516 dflt) && connCheck (level13.getD 516 dflt) &&
    !graphPlanarDecision (level13.getD 516 dflt)) = true := by
  decide +kernel

theorem props13_517 : (graphEndpointDecision (level13.getD 517 dflt) && connCheck (level13.getD 517 dflt) &&
    !graphPlanarDecision (level13.getD 517 dflt)) = true := by
  decide +kernel

theorem props13_518 : (graphEndpointDecision (level13.getD 518 dflt) && connCheck (level13.getD 518 dflt) &&
    !graphPlanarDecision (level13.getD 518 dflt)) = true := by
  decide +kernel

theorem props13_519 : (graphEndpointDecision (level13.getD 519 dflt) && connCheck (level13.getD 519 dflt) &&
    !graphPlanarDecision (level13.getD 519 dflt)) = true := by
  decide +kernel

theorem props13_chunk51 : ∀ i ∈ List.range' 510 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 510 ∨ i = 511 ∨ i = 512 ∨ i = 513 ∨ i = 514 ∨ i = 515 ∨ i = 516 ∨ i = 517 ∨ i = 518 ∨ i = 519 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_510, props13_511, props13_512, props13_513, props13_514, props13_515, props13_516, props13_517, props13_518, props13_519]

end SymPlGH.Paper.Census
