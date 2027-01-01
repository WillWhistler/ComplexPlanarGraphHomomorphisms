module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_820 : (graphEndpointDecision (level13.getD 820 dflt) && connCheck (level13.getD 820 dflt) &&
    !graphPlanarDecision (level13.getD 820 dflt)) = true := by
  decide +kernel

theorem props13_821 : (graphEndpointDecision (level13.getD 821 dflt) && connCheck (level13.getD 821 dflt) &&
    !graphPlanarDecision (level13.getD 821 dflt)) = true := by
  decide +kernel

theorem props13_822 : (graphEndpointDecision (level13.getD 822 dflt) && connCheck (level13.getD 822 dflt) &&
    !graphPlanarDecision (level13.getD 822 dflt)) = true := by
  decide +kernel

theorem props13_823 : (graphEndpointDecision (level13.getD 823 dflt) && connCheck (level13.getD 823 dflt) &&
    !graphPlanarDecision (level13.getD 823 dflt)) = true := by
  decide +kernel

theorem props13_824 : (graphEndpointDecision (level13.getD 824 dflt) && connCheck (level13.getD 824 dflt) &&
    !graphPlanarDecision (level13.getD 824 dflt)) = true := by
  decide +kernel

theorem props13_825 : (graphEndpointDecision (level13.getD 825 dflt) && connCheck (level13.getD 825 dflt) &&
    !graphPlanarDecision (level13.getD 825 dflt)) = true := by
  decide +kernel

theorem props13_826 : (graphEndpointDecision (level13.getD 826 dflt) && connCheck (level13.getD 826 dflt) &&
    !graphPlanarDecision (level13.getD 826 dflt)) = true := by
  decide +kernel

theorem props13_827 : (graphEndpointDecision (level13.getD 827 dflt) && connCheck (level13.getD 827 dflt) &&
    !graphPlanarDecision (level13.getD 827 dflt)) = true := by
  decide +kernel

theorem props13_828 : (graphEndpointDecision (level13.getD 828 dflt) && connCheck (level13.getD 828 dflt) &&
    !graphPlanarDecision (level13.getD 828 dflt)) = true := by
  decide +kernel

theorem props13_829 : (graphEndpointDecision (level13.getD 829 dflt) && connCheck (level13.getD 829 dflt) &&
    !graphPlanarDecision (level13.getD 829 dflt)) = true := by
  decide +kernel

theorem props13_chunk82 : ∀ i ∈ List.range' 820 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 820 ∨ i = 821 ∨ i = 822 ∨ i = 823 ∨ i = 824 ∨ i = 825 ∨ i = 826 ∨ i = 827 ∨ i = 828 ∨ i = 829 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_820, props13_821, props13_822, props13_823, props13_824, props13_825, props13_826, props13_827, props13_828, props13_829]

end SymPlGH.Paper.Census
