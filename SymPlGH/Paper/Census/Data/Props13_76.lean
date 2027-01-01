module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_760 : (graphEndpointDecision (level13.getD 760 dflt) && connCheck (level13.getD 760 dflt) &&
    !graphPlanarDecision (level13.getD 760 dflt)) = true := by
  decide +kernel

theorem props13_761 : (graphEndpointDecision (level13.getD 761 dflt) && connCheck (level13.getD 761 dflt) &&
    !graphPlanarDecision (level13.getD 761 dflt)) = true := by
  decide +kernel

theorem props13_762 : (graphEndpointDecision (level13.getD 762 dflt) && connCheck (level13.getD 762 dflt) &&
    !graphPlanarDecision (level13.getD 762 dflt)) = true := by
  decide +kernel

theorem props13_763 : (graphEndpointDecision (level13.getD 763 dflt) && connCheck (level13.getD 763 dflt) &&
    !graphPlanarDecision (level13.getD 763 dflt)) = true := by
  decide +kernel

theorem props13_764 : (graphEndpointDecision (level13.getD 764 dflt) && connCheck (level13.getD 764 dflt) &&
    !graphPlanarDecision (level13.getD 764 dflt)) = true := by
  decide +kernel

theorem props13_765 : (graphEndpointDecision (level13.getD 765 dflt) && connCheck (level13.getD 765 dflt) &&
    !graphPlanarDecision (level13.getD 765 dflt)) = true := by
  decide +kernel

theorem props13_766 : (graphEndpointDecision (level13.getD 766 dflt) && connCheck (level13.getD 766 dflt) &&
    !graphPlanarDecision (level13.getD 766 dflt)) = true := by
  decide +kernel

theorem props13_767 : (graphEndpointDecision (level13.getD 767 dflt) && connCheck (level13.getD 767 dflt) &&
    !graphPlanarDecision (level13.getD 767 dflt)) = true := by
  decide +kernel

theorem props13_768 : (graphEndpointDecision (level13.getD 768 dflt) && connCheck (level13.getD 768 dflt) &&
    !graphPlanarDecision (level13.getD 768 dflt)) = true := by
  decide +kernel

theorem props13_769 : (graphEndpointDecision (level13.getD 769 dflt) && connCheck (level13.getD 769 dflt) &&
    !graphPlanarDecision (level13.getD 769 dflt)) = true := by
  decide +kernel

theorem props13_chunk76 : ∀ i ∈ List.range' 760 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 760 ∨ i = 761 ∨ i = 762 ∨ i = 763 ∨ i = 764 ∨ i = 765 ∨ i = 766 ∨ i = 767 ∨ i = 768 ∨ i = 769 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_760, props13_761, props13_762, props13_763, props13_764, props13_765, props13_766, props13_767, props13_768, props13_769]

end SymPlGH.Paper.Census
