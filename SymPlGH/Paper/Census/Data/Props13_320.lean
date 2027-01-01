module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_3200 : (graphEndpointDecision (level13.getD 3200 dflt) && connCheck (level13.getD 3200 dflt) &&
    !graphPlanarDecision (level13.getD 3200 dflt)) = true := by
  decide +kernel

theorem props13_3201 : (graphEndpointDecision (level13.getD 3201 dflt) && connCheck (level13.getD 3201 dflt) &&
    !graphPlanarDecision (level13.getD 3201 dflt)) = true := by
  decide +kernel

theorem props13_3202 : (graphEndpointDecision (level13.getD 3202 dflt) && connCheck (level13.getD 3202 dflt) &&
    !graphPlanarDecision (level13.getD 3202 dflt)) = true := by
  decide +kernel

theorem props13_3203 : (graphEndpointDecision (level13.getD 3203 dflt) && connCheck (level13.getD 3203 dflt) &&
    !graphPlanarDecision (level13.getD 3203 dflt)) = true := by
  decide +kernel

theorem props13_3204 : (graphEndpointDecision (level13.getD 3204 dflt) && connCheck (level13.getD 3204 dflt) &&
    !graphPlanarDecision (level13.getD 3204 dflt)) = true := by
  decide +kernel

theorem props13_3205 : (graphEndpointDecision (level13.getD 3205 dflt) && connCheck (level13.getD 3205 dflt) &&
    !graphPlanarDecision (level13.getD 3205 dflt)) = true := by
  decide +kernel

theorem props13_3206 : (graphEndpointDecision (level13.getD 3206 dflt) && connCheck (level13.getD 3206 dflt) &&
    !graphPlanarDecision (level13.getD 3206 dflt)) = true := by
  decide +kernel

theorem props13_3207 : (graphEndpointDecision (level13.getD 3207 dflt) && connCheck (level13.getD 3207 dflt) &&
    !graphPlanarDecision (level13.getD 3207 dflt)) = true := by
  decide +kernel

theorem props13_3208 : (graphEndpointDecision (level13.getD 3208 dflt) && connCheck (level13.getD 3208 dflt) &&
    !graphPlanarDecision (level13.getD 3208 dflt)) = true := by
  decide +kernel

theorem props13_3209 : (graphEndpointDecision (level13.getD 3209 dflt) && connCheck (level13.getD 3209 dflt) &&
    !graphPlanarDecision (level13.getD 3209 dflt)) = true := by
  decide +kernel

theorem props13_chunk320 : ∀ i ∈ List.range' 3200 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 3200 ∨ i = 3201 ∨ i = 3202 ∨ i = 3203 ∨ i = 3204 ∨ i = 3205 ∨ i = 3206 ∨ i = 3207 ∨ i = 3208 ∨ i = 3209 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_3200, props13_3201, props13_3202, props13_3203, props13_3204, props13_3205, props13_3206, props13_3207, props13_3208, props13_3209]

end SymPlGH.Paper.Census
