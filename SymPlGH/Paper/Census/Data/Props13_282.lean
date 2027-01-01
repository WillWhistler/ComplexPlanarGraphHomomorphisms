module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_2820 : (graphEndpointDecision (level13.getD 2820 dflt) && connCheck (level13.getD 2820 dflt) &&
    !graphPlanarDecision (level13.getD 2820 dflt)) = true := by
  decide +kernel

theorem props13_2821 : (graphEndpointDecision (level13.getD 2821 dflt) && connCheck (level13.getD 2821 dflt) &&
    !graphPlanarDecision (level13.getD 2821 dflt)) = true := by
  decide +kernel

theorem props13_2822 : (graphEndpointDecision (level13.getD 2822 dflt) && connCheck (level13.getD 2822 dflt) &&
    !graphPlanarDecision (level13.getD 2822 dflt)) = true := by
  decide +kernel

theorem props13_2823 : (graphEndpointDecision (level13.getD 2823 dflt) && connCheck (level13.getD 2823 dflt) &&
    !graphPlanarDecision (level13.getD 2823 dflt)) = true := by
  decide +kernel

theorem props13_2824 : (graphEndpointDecision (level13.getD 2824 dflt) && connCheck (level13.getD 2824 dflt) &&
    !graphPlanarDecision (level13.getD 2824 dflt)) = true := by
  decide +kernel

theorem props13_2825 : (graphEndpointDecision (level13.getD 2825 dflt) && connCheck (level13.getD 2825 dflt) &&
    !graphPlanarDecision (level13.getD 2825 dflt)) = true := by
  decide +kernel

theorem props13_2826 : (graphEndpointDecision (level13.getD 2826 dflt) && connCheck (level13.getD 2826 dflt) &&
    !graphPlanarDecision (level13.getD 2826 dflt)) = true := by
  decide +kernel

theorem props13_2827 : (graphEndpointDecision (level13.getD 2827 dflt) && connCheck (level13.getD 2827 dflt) &&
    !graphPlanarDecision (level13.getD 2827 dflt)) = true := by
  decide +kernel

theorem props13_2828 : (graphEndpointDecision (level13.getD 2828 dflt) && connCheck (level13.getD 2828 dflt) &&
    !graphPlanarDecision (level13.getD 2828 dflt)) = true := by
  decide +kernel

theorem props13_2829 : (graphEndpointDecision (level13.getD 2829 dflt) && connCheck (level13.getD 2829 dflt) &&
    !graphPlanarDecision (level13.getD 2829 dflt)) = true := by
  decide +kernel

theorem props13_chunk282 : ∀ i ∈ List.range' 2820 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 2820 ∨ i = 2821 ∨ i = 2822 ∨ i = 2823 ∨ i = 2824 ∨ i = 2825 ∨ i = 2826 ∨ i = 2827 ∨ i = 2828 ∨ i = 2829 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_2820, props13_2821, props13_2822, props13_2823, props13_2824, props13_2825, props13_2826, props13_2827, props13_2828, props13_2829]

end SymPlGH.Paper.Census
