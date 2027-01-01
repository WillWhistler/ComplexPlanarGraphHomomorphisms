module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_2760 : (graphEndpointDecision (level13.getD 2760 dflt) && connCheck (level13.getD 2760 dflt) &&
    !graphPlanarDecision (level13.getD 2760 dflt)) = true := by
  decide +kernel

theorem props13_2761 : (graphEndpointDecision (level13.getD 2761 dflt) && connCheck (level13.getD 2761 dflt) &&
    !graphPlanarDecision (level13.getD 2761 dflt)) = true := by
  decide +kernel

theorem props13_2762 : (graphEndpointDecision (level13.getD 2762 dflt) && connCheck (level13.getD 2762 dflt) &&
    !graphPlanarDecision (level13.getD 2762 dflt)) = true := by
  decide +kernel

theorem props13_2763 : (graphEndpointDecision (level13.getD 2763 dflt) && connCheck (level13.getD 2763 dflt) &&
    !graphPlanarDecision (level13.getD 2763 dflt)) = true := by
  decide +kernel

theorem props13_2764 : (graphEndpointDecision (level13.getD 2764 dflt) && connCheck (level13.getD 2764 dflt) &&
    !graphPlanarDecision (level13.getD 2764 dflt)) = true := by
  decide +kernel

theorem props13_2765 : (graphEndpointDecision (level13.getD 2765 dflt) && connCheck (level13.getD 2765 dflt) &&
    !graphPlanarDecision (level13.getD 2765 dflt)) = true := by
  decide +kernel

theorem props13_2766 : (graphEndpointDecision (level13.getD 2766 dflt) && connCheck (level13.getD 2766 dflt) &&
    !graphPlanarDecision (level13.getD 2766 dflt)) = true := by
  decide +kernel

theorem props13_2767 : (graphEndpointDecision (level13.getD 2767 dflt) && connCheck (level13.getD 2767 dflt) &&
    !graphPlanarDecision (level13.getD 2767 dflt)) = true := by
  decide +kernel

theorem props13_2768 : (graphEndpointDecision (level13.getD 2768 dflt) && connCheck (level13.getD 2768 dflt) &&
    !graphPlanarDecision (level13.getD 2768 dflt)) = true := by
  decide +kernel

theorem props13_2769 : (graphEndpointDecision (level13.getD 2769 dflt) && connCheck (level13.getD 2769 dflt) &&
    !graphPlanarDecision (level13.getD 2769 dflt)) = true := by
  decide +kernel

theorem props13_chunk276 : ∀ i ∈ List.range' 2760 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 2760 ∨ i = 2761 ∨ i = 2762 ∨ i = 2763 ∨ i = 2764 ∨ i = 2765 ∨ i = 2766 ∨ i = 2767 ∨ i = 2768 ∨ i = 2769 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_2760, props13_2761, props13_2762, props13_2763, props13_2764, props13_2765, props13_2766, props13_2767, props13_2768, props13_2769]

end SymPlGH.Paper.Census
