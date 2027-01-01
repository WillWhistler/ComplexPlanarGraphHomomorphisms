module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_3960 : (graphEndpointDecision (level13.getD 3960 dflt) && connCheck (level13.getD 3960 dflt) &&
    !graphPlanarDecision (level13.getD 3960 dflt)) = true := by
  decide +kernel

theorem props13_3961 : (graphEndpointDecision (level13.getD 3961 dflt) && connCheck (level13.getD 3961 dflt) &&
    !graphPlanarDecision (level13.getD 3961 dflt)) = true := by
  decide +kernel

theorem props13_3962 : (graphEndpointDecision (level13.getD 3962 dflt) && connCheck (level13.getD 3962 dflt) &&
    !graphPlanarDecision (level13.getD 3962 dflt)) = true := by
  decide +kernel

theorem props13_3963 : (graphEndpointDecision (level13.getD 3963 dflt) && connCheck (level13.getD 3963 dflt) &&
    !graphPlanarDecision (level13.getD 3963 dflt)) = true := by
  decide +kernel

theorem props13_3964 : (graphEndpointDecision (level13.getD 3964 dflt) && connCheck (level13.getD 3964 dflt) &&
    !graphPlanarDecision (level13.getD 3964 dflt)) = true := by
  decide +kernel

theorem props13_3965 : (graphEndpointDecision (level13.getD 3965 dflt) && connCheck (level13.getD 3965 dflt) &&
    !graphPlanarDecision (level13.getD 3965 dflt)) = true := by
  decide +kernel

theorem props13_3966 : (graphEndpointDecision (level13.getD 3966 dflt) && connCheck (level13.getD 3966 dflt) &&
    !graphPlanarDecision (level13.getD 3966 dflt)) = true := by
  decide +kernel

theorem props13_3967 : (graphEndpointDecision (level13.getD 3967 dflt) && connCheck (level13.getD 3967 dflt) &&
    !graphPlanarDecision (level13.getD 3967 dflt)) = true := by
  decide +kernel

theorem props13_3968 : (graphEndpointDecision (level13.getD 3968 dflt) && connCheck (level13.getD 3968 dflt) &&
    !graphPlanarDecision (level13.getD 3968 dflt)) = true := by
  decide +kernel

theorem props13_3969 : (graphEndpointDecision (level13.getD 3969 dflt) && connCheck (level13.getD 3969 dflt) &&
    !graphPlanarDecision (level13.getD 3969 dflt)) = true := by
  decide +kernel

theorem props13_chunk396 : ∀ i ∈ List.range' 3960 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 3960 ∨ i = 3961 ∨ i = 3962 ∨ i = 3963 ∨ i = 3964 ∨ i = 3965 ∨ i = 3966 ∨ i = 3967 ∨ i = 3968 ∨ i = 3969 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_3960, props13_3961, props13_3962, props13_3963, props13_3964, props13_3965, props13_3966, props13_3967, props13_3968, props13_3969]

end SymPlGH.Paper.Census
