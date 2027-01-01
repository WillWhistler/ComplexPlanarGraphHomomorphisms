module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_3190 : (graphEndpointDecision (level13.getD 3190 dflt) && connCheck (level13.getD 3190 dflt) &&
    !graphPlanarDecision (level13.getD 3190 dflt)) = true := by
  decide +kernel

theorem props13_3191 : (graphEndpointDecision (level13.getD 3191 dflt) && connCheck (level13.getD 3191 dflt) &&
    !graphPlanarDecision (level13.getD 3191 dflt)) = true := by
  decide +kernel

theorem props13_3192 : (graphEndpointDecision (level13.getD 3192 dflt) && connCheck (level13.getD 3192 dflt) &&
    !graphPlanarDecision (level13.getD 3192 dflt)) = true := by
  decide +kernel

theorem props13_3193 : (graphEndpointDecision (level13.getD 3193 dflt) && connCheck (level13.getD 3193 dflt) &&
    !graphPlanarDecision (level13.getD 3193 dflt)) = true := by
  decide +kernel

theorem props13_3194 : (graphEndpointDecision (level13.getD 3194 dflt) && connCheck (level13.getD 3194 dflt) &&
    !graphPlanarDecision (level13.getD 3194 dflt)) = true := by
  decide +kernel

theorem props13_3195 : (graphEndpointDecision (level13.getD 3195 dflt) && connCheck (level13.getD 3195 dflt) &&
    !graphPlanarDecision (level13.getD 3195 dflt)) = true := by
  decide +kernel

theorem props13_3196 : (graphEndpointDecision (level13.getD 3196 dflt) && connCheck (level13.getD 3196 dflt) &&
    !graphPlanarDecision (level13.getD 3196 dflt)) = true := by
  decide +kernel

theorem props13_3197 : (graphEndpointDecision (level13.getD 3197 dflt) && connCheck (level13.getD 3197 dflt) &&
    !graphPlanarDecision (level13.getD 3197 dflt)) = true := by
  decide +kernel

theorem props13_3198 : (graphEndpointDecision (level13.getD 3198 dflt) && connCheck (level13.getD 3198 dflt) &&
    !graphPlanarDecision (level13.getD 3198 dflt)) = true := by
  decide +kernel

theorem props13_3199 : (graphEndpointDecision (level13.getD 3199 dflt) && connCheck (level13.getD 3199 dflt) &&
    !graphPlanarDecision (level13.getD 3199 dflt)) = true := by
  decide +kernel

theorem props13_chunk319 : ∀ i ∈ List.range' 3190 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 3190 ∨ i = 3191 ∨ i = 3192 ∨ i = 3193 ∨ i = 3194 ∨ i = 3195 ∨ i = 3196 ∨ i = 3197 ∨ i = 3198 ∨ i = 3199 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_3190, props13_3191, props13_3192, props13_3193, props13_3194, props13_3195, props13_3196, props13_3197, props13_3198, props13_3199]

end SymPlGH.Paper.Census
