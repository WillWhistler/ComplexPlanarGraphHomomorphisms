module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_3170 : (graphEndpointDecision (level13.getD 3170 dflt) && connCheck (level13.getD 3170 dflt) &&
    !graphPlanarDecision (level13.getD 3170 dflt)) = true := by
  decide +kernel

theorem props13_3171 : (graphEndpointDecision (level13.getD 3171 dflt) && connCheck (level13.getD 3171 dflt) &&
    !graphPlanarDecision (level13.getD 3171 dflt)) = true := by
  decide +kernel

theorem props13_3172 : (graphEndpointDecision (level13.getD 3172 dflt) && connCheck (level13.getD 3172 dflt) &&
    !graphPlanarDecision (level13.getD 3172 dflt)) = true := by
  decide +kernel

theorem props13_3173 : (graphEndpointDecision (level13.getD 3173 dflt) && connCheck (level13.getD 3173 dflt) &&
    !graphPlanarDecision (level13.getD 3173 dflt)) = true := by
  decide +kernel

theorem props13_3174 : (graphEndpointDecision (level13.getD 3174 dflt) && connCheck (level13.getD 3174 dflt) &&
    !graphPlanarDecision (level13.getD 3174 dflt)) = true := by
  decide +kernel

theorem props13_3175 : (graphEndpointDecision (level13.getD 3175 dflt) && connCheck (level13.getD 3175 dflt) &&
    !graphPlanarDecision (level13.getD 3175 dflt)) = true := by
  decide +kernel

theorem props13_3176 : (graphEndpointDecision (level13.getD 3176 dflt) && connCheck (level13.getD 3176 dflt) &&
    !graphPlanarDecision (level13.getD 3176 dflt)) = true := by
  decide +kernel

theorem props13_3177 : (graphEndpointDecision (level13.getD 3177 dflt) && connCheck (level13.getD 3177 dflt) &&
    !graphPlanarDecision (level13.getD 3177 dflt)) = true := by
  decide +kernel

theorem props13_3178 : (graphEndpointDecision (level13.getD 3178 dflt) && connCheck (level13.getD 3178 dflt) &&
    !graphPlanarDecision (level13.getD 3178 dflt)) = true := by
  decide +kernel

theorem props13_3179 : (graphEndpointDecision (level13.getD 3179 dflt) && connCheck (level13.getD 3179 dflt) &&
    !graphPlanarDecision (level13.getD 3179 dflt)) = true := by
  decide +kernel

theorem props13_chunk317 : ∀ i ∈ List.range' 3170 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 3170 ∨ i = 3171 ∨ i = 3172 ∨ i = 3173 ∨ i = 3174 ∨ i = 3175 ∨ i = 3176 ∨ i = 3177 ∨ i = 3178 ∨ i = 3179 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_3170, props13_3171, props13_3172, props13_3173, props13_3174, props13_3175, props13_3176, props13_3177, props13_3178, props13_3179]

end SymPlGH.Paper.Census
