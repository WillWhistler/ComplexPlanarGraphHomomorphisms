module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_3870 : (graphEndpointDecision (level13.getD 3870 dflt) && connCheck (level13.getD 3870 dflt) &&
    !graphPlanarDecision (level13.getD 3870 dflt)) = true := by
  decide +kernel

theorem props13_3871 : (graphEndpointDecision (level13.getD 3871 dflt) && connCheck (level13.getD 3871 dflt) &&
    !graphPlanarDecision (level13.getD 3871 dflt)) = true := by
  decide +kernel

theorem props13_3872 : (graphEndpointDecision (level13.getD 3872 dflt) && connCheck (level13.getD 3872 dflt) &&
    !graphPlanarDecision (level13.getD 3872 dflt)) = true := by
  decide +kernel

theorem props13_3873 : (graphEndpointDecision (level13.getD 3873 dflt) && connCheck (level13.getD 3873 dflt) &&
    !graphPlanarDecision (level13.getD 3873 dflt)) = true := by
  decide +kernel

theorem props13_3874 : (graphEndpointDecision (level13.getD 3874 dflt) && connCheck (level13.getD 3874 dflt) &&
    !graphPlanarDecision (level13.getD 3874 dflt)) = true := by
  decide +kernel

theorem props13_3875 : (graphEndpointDecision (level13.getD 3875 dflt) && connCheck (level13.getD 3875 dflt) &&
    !graphPlanarDecision (level13.getD 3875 dflt)) = true := by
  decide +kernel

theorem props13_3876 : (graphEndpointDecision (level13.getD 3876 dflt) && connCheck (level13.getD 3876 dflt) &&
    !graphPlanarDecision (level13.getD 3876 dflt)) = true := by
  decide +kernel

theorem props13_3877 : (graphEndpointDecision (level13.getD 3877 dflt) && connCheck (level13.getD 3877 dflt) &&
    !graphPlanarDecision (level13.getD 3877 dflt)) = true := by
  decide +kernel

theorem props13_3878 : (graphEndpointDecision (level13.getD 3878 dflt) && connCheck (level13.getD 3878 dflt) &&
    !graphPlanarDecision (level13.getD 3878 dflt)) = true := by
  decide +kernel

theorem props13_3879 : (graphEndpointDecision (level13.getD 3879 dflt) && connCheck (level13.getD 3879 dflt) &&
    !graphPlanarDecision (level13.getD 3879 dflt)) = true := by
  decide +kernel

theorem props13_chunk387 : ∀ i ∈ List.range' 3870 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 3870 ∨ i = 3871 ∨ i = 3872 ∨ i = 3873 ∨ i = 3874 ∨ i = 3875 ∨ i = 3876 ∨ i = 3877 ∨ i = 3878 ∨ i = 3879 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_3870, props13_3871, props13_3872, props13_3873, props13_3874, props13_3875, props13_3876, props13_3877, props13_3878, props13_3879]

end SymPlGH.Paper.Census
