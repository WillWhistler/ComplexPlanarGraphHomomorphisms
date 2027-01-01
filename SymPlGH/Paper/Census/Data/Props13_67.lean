module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_670 : (graphEndpointDecision (level13.getD 670 dflt) && connCheck (level13.getD 670 dflt) &&
    !graphPlanarDecision (level13.getD 670 dflt)) = true := by
  decide +kernel

theorem props13_671 : (graphEndpointDecision (level13.getD 671 dflt) && connCheck (level13.getD 671 dflt) &&
    !graphPlanarDecision (level13.getD 671 dflt)) = true := by
  decide +kernel

theorem props13_672 : (graphEndpointDecision (level13.getD 672 dflt) && connCheck (level13.getD 672 dflt) &&
    !graphPlanarDecision (level13.getD 672 dflt)) = true := by
  decide +kernel

theorem props13_673 : (graphEndpointDecision (level13.getD 673 dflt) && connCheck (level13.getD 673 dflt) &&
    !graphPlanarDecision (level13.getD 673 dflt)) = true := by
  decide +kernel

theorem props13_674 : (graphEndpointDecision (level13.getD 674 dflt) && connCheck (level13.getD 674 dflt) &&
    !graphPlanarDecision (level13.getD 674 dflt)) = true := by
  decide +kernel

theorem props13_675 : (graphEndpointDecision (level13.getD 675 dflt) && connCheck (level13.getD 675 dflt) &&
    !graphPlanarDecision (level13.getD 675 dflt)) = true := by
  decide +kernel

theorem props13_676 : (graphEndpointDecision (level13.getD 676 dflt) && connCheck (level13.getD 676 dflt) &&
    !graphPlanarDecision (level13.getD 676 dflt)) = true := by
  decide +kernel

theorem props13_677 : (graphEndpointDecision (level13.getD 677 dflt) && connCheck (level13.getD 677 dflt) &&
    !graphPlanarDecision (level13.getD 677 dflt)) = true := by
  decide +kernel

theorem props13_678 : (graphEndpointDecision (level13.getD 678 dflt) && connCheck (level13.getD 678 dflt) &&
    !graphPlanarDecision (level13.getD 678 dflt)) = true := by
  decide +kernel

theorem props13_679 : (graphEndpointDecision (level13.getD 679 dflt) && connCheck (level13.getD 679 dflt) &&
    !graphPlanarDecision (level13.getD 679 dflt)) = true := by
  decide +kernel

theorem props13_chunk67 : ∀ i ∈ List.range' 670 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 670 ∨ i = 671 ∨ i = 672 ∨ i = 673 ∨ i = 674 ∨ i = 675 ∨ i = 676 ∨ i = 677 ∨ i = 678 ∨ i = 679 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_670, props13_671, props13_672, props13_673, props13_674, props13_675, props13_676, props13_677, props13_678, props13_679]

end SymPlGH.Paper.Census
