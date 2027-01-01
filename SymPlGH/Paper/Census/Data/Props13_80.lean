module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_800 : (graphEndpointDecision (level13.getD 800 dflt) && connCheck (level13.getD 800 dflt) &&
    !graphPlanarDecision (level13.getD 800 dflt)) = true := by
  decide +kernel

theorem props13_801 : (graphEndpointDecision (level13.getD 801 dflt) && connCheck (level13.getD 801 dflt) &&
    !graphPlanarDecision (level13.getD 801 dflt)) = true := by
  decide +kernel

theorem props13_802 : (graphEndpointDecision (level13.getD 802 dflt) && connCheck (level13.getD 802 dflt) &&
    !graphPlanarDecision (level13.getD 802 dflt)) = true := by
  decide +kernel

theorem props13_803 : (graphEndpointDecision (level13.getD 803 dflt) && connCheck (level13.getD 803 dflt) &&
    !graphPlanarDecision (level13.getD 803 dflt)) = true := by
  decide +kernel

theorem props13_804 : (graphEndpointDecision (level13.getD 804 dflt) && connCheck (level13.getD 804 dflt) &&
    !graphPlanarDecision (level13.getD 804 dflt)) = true := by
  decide +kernel

theorem props13_805 : (graphEndpointDecision (level13.getD 805 dflt) && connCheck (level13.getD 805 dflt) &&
    !graphPlanarDecision (level13.getD 805 dflt)) = true := by
  decide +kernel

theorem props13_806 : (graphEndpointDecision (level13.getD 806 dflt) && connCheck (level13.getD 806 dflt) &&
    !graphPlanarDecision (level13.getD 806 dflt)) = true := by
  decide +kernel

theorem props13_807 : (graphEndpointDecision (level13.getD 807 dflt) && connCheck (level13.getD 807 dflt) &&
    !graphPlanarDecision (level13.getD 807 dflt)) = true := by
  decide +kernel

theorem props13_808 : (graphEndpointDecision (level13.getD 808 dflt) && connCheck (level13.getD 808 dflt) &&
    !graphPlanarDecision (level13.getD 808 dflt)) = true := by
  decide +kernel

theorem props13_809 : (graphEndpointDecision (level13.getD 809 dflt) && connCheck (level13.getD 809 dflt) &&
    !graphPlanarDecision (level13.getD 809 dflt)) = true := by
  decide +kernel

theorem props13_chunk80 : ∀ i ∈ List.range' 800 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 800 ∨ i = 801 ∨ i = 802 ∨ i = 803 ∨ i = 804 ∨ i = 805 ∨ i = 806 ∨ i = 807 ∨ i = 808 ∨ i = 809 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_800, props13_801, props13_802, props13_803, props13_804, props13_805, props13_806, props13_807, props13_808, props13_809]

end SymPlGH.Paper.Census
