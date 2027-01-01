module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_2740 : (graphEndpointDecision (level13.getD 2740 dflt) && connCheck (level13.getD 2740 dflt) &&
    !graphPlanarDecision (level13.getD 2740 dflt)) = true := by
  decide +kernel

theorem props13_2741 : (graphEndpointDecision (level13.getD 2741 dflt) && connCheck (level13.getD 2741 dflt) &&
    !graphPlanarDecision (level13.getD 2741 dflt)) = true := by
  decide +kernel

theorem props13_2742 : (graphEndpointDecision (level13.getD 2742 dflt) && connCheck (level13.getD 2742 dflt) &&
    !graphPlanarDecision (level13.getD 2742 dflt)) = true := by
  decide +kernel

theorem props13_2743 : (graphEndpointDecision (level13.getD 2743 dflt) && connCheck (level13.getD 2743 dflt) &&
    !graphPlanarDecision (level13.getD 2743 dflt)) = true := by
  decide +kernel

theorem props13_2744 : (graphEndpointDecision (level13.getD 2744 dflt) && connCheck (level13.getD 2744 dflt) &&
    !graphPlanarDecision (level13.getD 2744 dflt)) = true := by
  decide +kernel

theorem props13_2745 : (graphEndpointDecision (level13.getD 2745 dflt) && connCheck (level13.getD 2745 dflt) &&
    !graphPlanarDecision (level13.getD 2745 dflt)) = true := by
  decide +kernel

theorem props13_2746 : (graphEndpointDecision (level13.getD 2746 dflt) && connCheck (level13.getD 2746 dflt) &&
    !graphPlanarDecision (level13.getD 2746 dflt)) = true := by
  decide +kernel

theorem props13_2747 : (graphEndpointDecision (level13.getD 2747 dflt) && connCheck (level13.getD 2747 dflt) &&
    !graphPlanarDecision (level13.getD 2747 dflt)) = true := by
  decide +kernel

theorem props13_2748 : (graphEndpointDecision (level13.getD 2748 dflt) && connCheck (level13.getD 2748 dflt) &&
    !graphPlanarDecision (level13.getD 2748 dflt)) = true := by
  decide +kernel

theorem props13_2749 : (graphEndpointDecision (level13.getD 2749 dflt) && connCheck (level13.getD 2749 dflt) &&
    !graphPlanarDecision (level13.getD 2749 dflt)) = true := by
  decide +kernel

theorem props13_chunk274 : ∀ i ∈ List.range' 2740 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 2740 ∨ i = 2741 ∨ i = 2742 ∨ i = 2743 ∨ i = 2744 ∨ i = 2745 ∨ i = 2746 ∨ i = 2747 ∨ i = 2748 ∨ i = 2749 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_2740, props13_2741, props13_2742, props13_2743, props13_2744, props13_2745, props13_2746, props13_2747, props13_2748, props13_2749]

end SymPlGH.Paper.Census
