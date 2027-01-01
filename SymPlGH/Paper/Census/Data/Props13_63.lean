module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_630 : (graphEndpointDecision (level13.getD 630 dflt) && connCheck (level13.getD 630 dflt) &&
    !graphPlanarDecision (level13.getD 630 dflt)) = true := by
  decide +kernel

theorem props13_631 : (graphEndpointDecision (level13.getD 631 dflt) && connCheck (level13.getD 631 dflt) &&
    !graphPlanarDecision (level13.getD 631 dflt)) = true := by
  decide +kernel

theorem props13_632 : (graphEndpointDecision (level13.getD 632 dflt) && connCheck (level13.getD 632 dflt) &&
    !graphPlanarDecision (level13.getD 632 dflt)) = true := by
  decide +kernel

theorem props13_633 : (graphEndpointDecision (level13.getD 633 dflt) && connCheck (level13.getD 633 dflt) &&
    !graphPlanarDecision (level13.getD 633 dflt)) = true := by
  decide +kernel

theorem props13_634 : (graphEndpointDecision (level13.getD 634 dflt) && connCheck (level13.getD 634 dflt) &&
    !graphPlanarDecision (level13.getD 634 dflt)) = true := by
  decide +kernel

theorem props13_635 : (graphEndpointDecision (level13.getD 635 dflt) && connCheck (level13.getD 635 dflt) &&
    !graphPlanarDecision (level13.getD 635 dflt)) = true := by
  decide +kernel

theorem props13_636 : (graphEndpointDecision (level13.getD 636 dflt) && connCheck (level13.getD 636 dflt) &&
    !graphPlanarDecision (level13.getD 636 dflt)) = true := by
  decide +kernel

theorem props13_637 : (graphEndpointDecision (level13.getD 637 dflt) && connCheck (level13.getD 637 dflt) &&
    !graphPlanarDecision (level13.getD 637 dflt)) = true := by
  decide +kernel

theorem props13_638 : (graphEndpointDecision (level13.getD 638 dflt) && connCheck (level13.getD 638 dflt) &&
    !graphPlanarDecision (level13.getD 638 dflt)) = true := by
  decide +kernel

theorem props13_639 : (graphEndpointDecision (level13.getD 639 dflt) && connCheck (level13.getD 639 dflt) &&
    !graphPlanarDecision (level13.getD 639 dflt)) = true := by
  decide +kernel

theorem props13_chunk63 : ∀ i ∈ List.range' 630 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 630 ∨ i = 631 ∨ i = 632 ∨ i = 633 ∨ i = 634 ∨ i = 635 ∨ i = 636 ∨ i = 637 ∨ i = 638 ∨ i = 639 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_630, props13_631, props13_632, props13_633, props13_634, props13_635, props13_636, props13_637, props13_638, props13_639]

end SymPlGH.Paper.Census
