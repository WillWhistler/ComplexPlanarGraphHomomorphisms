module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_3140 : (graphEndpointDecision (level13.getD 3140 dflt) && connCheck (level13.getD 3140 dflt) &&
    !graphPlanarDecision (level13.getD 3140 dflt)) = true := by
  decide +kernel

theorem props13_3141 : (graphEndpointDecision (level13.getD 3141 dflt) && connCheck (level13.getD 3141 dflt) &&
    !graphPlanarDecision (level13.getD 3141 dflt)) = true := by
  decide +kernel

theorem props13_3142 : (graphEndpointDecision (level13.getD 3142 dflt) && connCheck (level13.getD 3142 dflt) &&
    !graphPlanarDecision (level13.getD 3142 dflt)) = true := by
  decide +kernel

theorem props13_3143 : (graphEndpointDecision (level13.getD 3143 dflt) && connCheck (level13.getD 3143 dflt) &&
    !graphPlanarDecision (level13.getD 3143 dflt)) = true := by
  decide +kernel

theorem props13_3144 : (graphEndpointDecision (level13.getD 3144 dflt) && connCheck (level13.getD 3144 dflt) &&
    !graphPlanarDecision (level13.getD 3144 dflt)) = true := by
  decide +kernel

theorem props13_3145 : (graphEndpointDecision (level13.getD 3145 dflt) && connCheck (level13.getD 3145 dflt) &&
    !graphPlanarDecision (level13.getD 3145 dflt)) = true := by
  decide +kernel

theorem props13_3146 : (graphEndpointDecision (level13.getD 3146 dflt) && connCheck (level13.getD 3146 dflt) &&
    !graphPlanarDecision (level13.getD 3146 dflt)) = true := by
  decide +kernel

theorem props13_3147 : (graphEndpointDecision (level13.getD 3147 dflt) && connCheck (level13.getD 3147 dflt) &&
    !graphPlanarDecision (level13.getD 3147 dflt)) = true := by
  decide +kernel

theorem props13_3148 : (graphEndpointDecision (level13.getD 3148 dflt) && connCheck (level13.getD 3148 dflt) &&
    !graphPlanarDecision (level13.getD 3148 dflt)) = true := by
  decide +kernel

theorem props13_3149 : (graphEndpointDecision (level13.getD 3149 dflt) && connCheck (level13.getD 3149 dflt) &&
    !graphPlanarDecision (level13.getD 3149 dflt)) = true := by
  decide +kernel

theorem props13_chunk314 : ∀ i ∈ List.range' 3140 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 3140 ∨ i = 3141 ∨ i = 3142 ∨ i = 3143 ∨ i = 3144 ∨ i = 3145 ∨ i = 3146 ∨ i = 3147 ∨ i = 3148 ∨ i = 3149 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_3140, props13_3141, props13_3142, props13_3143, props13_3144, props13_3145, props13_3146, props13_3147, props13_3148, props13_3149]

end SymPlGH.Paper.Census
