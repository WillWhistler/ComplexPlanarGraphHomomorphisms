module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_3820 : (graphEndpointDecision (level13.getD 3820 dflt) && connCheck (level13.getD 3820 dflt) &&
    !graphPlanarDecision (level13.getD 3820 dflt)) = true := by
  decide +kernel

theorem props13_3821 : (graphEndpointDecision (level13.getD 3821 dflt) && connCheck (level13.getD 3821 dflt) &&
    !graphPlanarDecision (level13.getD 3821 dflt)) = true := by
  decide +kernel

theorem props13_3822 : (graphEndpointDecision (level13.getD 3822 dflt) && connCheck (level13.getD 3822 dflt) &&
    !graphPlanarDecision (level13.getD 3822 dflt)) = true := by
  decide +kernel

theorem props13_3823 : (graphEndpointDecision (level13.getD 3823 dflt) && connCheck (level13.getD 3823 dflt) &&
    !graphPlanarDecision (level13.getD 3823 dflt)) = true := by
  decide +kernel

theorem props13_3824 : (graphEndpointDecision (level13.getD 3824 dflt) && connCheck (level13.getD 3824 dflt) &&
    !graphPlanarDecision (level13.getD 3824 dflt)) = true := by
  decide +kernel

theorem props13_3825 : (graphEndpointDecision (level13.getD 3825 dflt) && connCheck (level13.getD 3825 dflt) &&
    !graphPlanarDecision (level13.getD 3825 dflt)) = true := by
  decide +kernel

theorem props13_3826 : (graphEndpointDecision (level13.getD 3826 dflt) && connCheck (level13.getD 3826 dflt) &&
    !graphPlanarDecision (level13.getD 3826 dflt)) = true := by
  decide +kernel

theorem props13_3827 : (graphEndpointDecision (level13.getD 3827 dflt) && connCheck (level13.getD 3827 dflt) &&
    !graphPlanarDecision (level13.getD 3827 dflt)) = true := by
  decide +kernel

theorem props13_3828 : (graphEndpointDecision (level13.getD 3828 dflt) && connCheck (level13.getD 3828 dflt) &&
    !graphPlanarDecision (level13.getD 3828 dflt)) = true := by
  decide +kernel

theorem props13_3829 : (graphEndpointDecision (level13.getD 3829 dflt) && connCheck (level13.getD 3829 dflt) &&
    !graphPlanarDecision (level13.getD 3829 dflt)) = true := by
  decide +kernel

theorem props13_chunk382 : ∀ i ∈ List.range' 3820 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 3820 ∨ i = 3821 ∨ i = 3822 ∨ i = 3823 ∨ i = 3824 ∨ i = 3825 ∨ i = 3826 ∨ i = 3827 ∨ i = 3828 ∨ i = 3829 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_3820, props13_3821, props13_3822, props13_3823, props13_3824, props13_3825, props13_3826, props13_3827, props13_3828, props13_3829]

end SymPlGH.Paper.Census
