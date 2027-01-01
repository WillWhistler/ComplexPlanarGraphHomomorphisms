module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_2730 : (graphEndpointDecision (level13.getD 2730 dflt) && connCheck (level13.getD 2730 dflt) &&
    !graphPlanarDecision (level13.getD 2730 dflt)) = true := by
  decide +kernel

theorem props13_2731 : (graphEndpointDecision (level13.getD 2731 dflt) && connCheck (level13.getD 2731 dflt) &&
    !graphPlanarDecision (level13.getD 2731 dflt)) = true := by
  decide +kernel

theorem props13_2732 : (graphEndpointDecision (level13.getD 2732 dflt) && connCheck (level13.getD 2732 dflt) &&
    !graphPlanarDecision (level13.getD 2732 dflt)) = true := by
  decide +kernel

theorem props13_2733 : (graphEndpointDecision (level13.getD 2733 dflt) && connCheck (level13.getD 2733 dflt) &&
    !graphPlanarDecision (level13.getD 2733 dflt)) = true := by
  decide +kernel

theorem props13_2734 : (graphEndpointDecision (level13.getD 2734 dflt) && connCheck (level13.getD 2734 dflt) &&
    !graphPlanarDecision (level13.getD 2734 dflt)) = true := by
  decide +kernel

theorem props13_2735 : (graphEndpointDecision (level13.getD 2735 dflt) && connCheck (level13.getD 2735 dflt) &&
    !graphPlanarDecision (level13.getD 2735 dflt)) = true := by
  decide +kernel

theorem props13_2736 : (graphEndpointDecision (level13.getD 2736 dflt) && connCheck (level13.getD 2736 dflt) &&
    !graphPlanarDecision (level13.getD 2736 dflt)) = true := by
  decide +kernel

theorem props13_2737 : (graphEndpointDecision (level13.getD 2737 dflt) && connCheck (level13.getD 2737 dflt) &&
    !graphPlanarDecision (level13.getD 2737 dflt)) = true := by
  decide +kernel

theorem props13_2738 : (graphEndpointDecision (level13.getD 2738 dflt) && connCheck (level13.getD 2738 dflt) &&
    !graphPlanarDecision (level13.getD 2738 dflt)) = true := by
  decide +kernel

theorem props13_2739 : (graphEndpointDecision (level13.getD 2739 dflt) && connCheck (level13.getD 2739 dflt) &&
    !graphPlanarDecision (level13.getD 2739 dflt)) = true := by
  decide +kernel

theorem props13_chunk273 : ∀ i ∈ List.range' 2730 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 2730 ∨ i = 2731 ∨ i = 2732 ∨ i = 2733 ∨ i = 2734 ∨ i = 2735 ∨ i = 2736 ∨ i = 2737 ∨ i = 2738 ∨ i = 2739 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_2730, props13_2731, props13_2732, props13_2733, props13_2734, props13_2735, props13_2736, props13_2737, props13_2738, props13_2739]

end SymPlGH.Paper.Census
