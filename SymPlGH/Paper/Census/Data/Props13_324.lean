module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_3240 : (graphEndpointDecision (level13.getD 3240 dflt) && connCheck (level13.getD 3240 dflt) &&
    !graphPlanarDecision (level13.getD 3240 dflt)) = true := by
  decide +kernel

theorem props13_3241 : (graphEndpointDecision (level13.getD 3241 dflt) && connCheck (level13.getD 3241 dflt) &&
    !graphPlanarDecision (level13.getD 3241 dflt)) = true := by
  decide +kernel

theorem props13_3242 : (graphEndpointDecision (level13.getD 3242 dflt) && connCheck (level13.getD 3242 dflt) &&
    !graphPlanarDecision (level13.getD 3242 dflt)) = true := by
  decide +kernel

theorem props13_3243 : (graphEndpointDecision (level13.getD 3243 dflt) && connCheck (level13.getD 3243 dflt) &&
    !graphPlanarDecision (level13.getD 3243 dflt)) = true := by
  decide +kernel

theorem props13_3244 : (graphEndpointDecision (level13.getD 3244 dflt) && connCheck (level13.getD 3244 dflt) &&
    !graphPlanarDecision (level13.getD 3244 dflt)) = true := by
  decide +kernel

theorem props13_3245 : (graphEndpointDecision (level13.getD 3245 dflt) && connCheck (level13.getD 3245 dflt) &&
    !graphPlanarDecision (level13.getD 3245 dflt)) = true := by
  decide +kernel

theorem props13_3246 : (graphEndpointDecision (level13.getD 3246 dflt) && connCheck (level13.getD 3246 dflt) &&
    !graphPlanarDecision (level13.getD 3246 dflt)) = true := by
  decide +kernel

theorem props13_3247 : (graphEndpointDecision (level13.getD 3247 dflt) && connCheck (level13.getD 3247 dflt) &&
    !graphPlanarDecision (level13.getD 3247 dflt)) = true := by
  decide +kernel

theorem props13_3248 : (graphEndpointDecision (level13.getD 3248 dflt) && connCheck (level13.getD 3248 dflt) &&
    !graphPlanarDecision (level13.getD 3248 dflt)) = true := by
  decide +kernel

theorem props13_3249 : (graphEndpointDecision (level13.getD 3249 dflt) && connCheck (level13.getD 3249 dflt) &&
    !graphPlanarDecision (level13.getD 3249 dflt)) = true := by
  decide +kernel

theorem props13_chunk324 : ∀ i ∈ List.range' 3240 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 3240 ∨ i = 3241 ∨ i = 3242 ∨ i = 3243 ∨ i = 3244 ∨ i = 3245 ∨ i = 3246 ∨ i = 3247 ∨ i = 3248 ∨ i = 3249 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_3240, props13_3241, props13_3242, props13_3243, props13_3244, props13_3245, props13_3246, props13_3247, props13_3248, props13_3249]

end SymPlGH.Paper.Census
