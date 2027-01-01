module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_3210 : (graphEndpointDecision (level13.getD 3210 dflt) && connCheck (level13.getD 3210 dflt) &&
    !graphPlanarDecision (level13.getD 3210 dflt)) = true := by
  decide +kernel

theorem props13_3211 : (graphEndpointDecision (level13.getD 3211 dflt) && connCheck (level13.getD 3211 dflt) &&
    !graphPlanarDecision (level13.getD 3211 dflt)) = true := by
  decide +kernel

theorem props13_3212 : (graphEndpointDecision (level13.getD 3212 dflt) && connCheck (level13.getD 3212 dflt) &&
    !graphPlanarDecision (level13.getD 3212 dflt)) = true := by
  decide +kernel

theorem props13_3213 : (graphEndpointDecision (level13.getD 3213 dflt) && connCheck (level13.getD 3213 dflt) &&
    !graphPlanarDecision (level13.getD 3213 dflt)) = true := by
  decide +kernel

theorem props13_3214 : (graphEndpointDecision (level13.getD 3214 dflt) && connCheck (level13.getD 3214 dflt) &&
    !graphPlanarDecision (level13.getD 3214 dflt)) = true := by
  decide +kernel

theorem props13_3215 : (graphEndpointDecision (level13.getD 3215 dflt) && connCheck (level13.getD 3215 dflt) &&
    !graphPlanarDecision (level13.getD 3215 dflt)) = true := by
  decide +kernel

theorem props13_3216 : (graphEndpointDecision (level13.getD 3216 dflt) && connCheck (level13.getD 3216 dflt) &&
    !graphPlanarDecision (level13.getD 3216 dflt)) = true := by
  decide +kernel

theorem props13_3217 : (graphEndpointDecision (level13.getD 3217 dflt) && connCheck (level13.getD 3217 dflt) &&
    !graphPlanarDecision (level13.getD 3217 dflt)) = true := by
  decide +kernel

theorem props13_3218 : (graphEndpointDecision (level13.getD 3218 dflt) && connCheck (level13.getD 3218 dflt) &&
    !graphPlanarDecision (level13.getD 3218 dflt)) = true := by
  decide +kernel

theorem props13_3219 : (graphEndpointDecision (level13.getD 3219 dflt) && connCheck (level13.getD 3219 dflt) &&
    !graphPlanarDecision (level13.getD 3219 dflt)) = true := by
  decide +kernel

theorem props13_chunk321 : ∀ i ∈ List.range' 3210 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 3210 ∨ i = 3211 ∨ i = 3212 ∨ i = 3213 ∨ i = 3214 ∨ i = 3215 ∨ i = 3216 ∨ i = 3217 ∨ i = 3218 ∨ i = 3219 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_3210, props13_3211, props13_3212, props13_3213, props13_3214, props13_3215, props13_3216, props13_3217, props13_3218, props13_3219]

end SymPlGH.Paper.Census
