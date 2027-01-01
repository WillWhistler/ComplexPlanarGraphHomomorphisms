module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_2200 : (graphEndpointDecision (level13.getD 2200 dflt) && connCheck (level13.getD 2200 dflt) &&
    !graphPlanarDecision (level13.getD 2200 dflt)) = true := by
  decide +kernel

theorem props13_2201 : (graphEndpointDecision (level13.getD 2201 dflt) && connCheck (level13.getD 2201 dflt) &&
    !graphPlanarDecision (level13.getD 2201 dflt)) = true := by
  decide +kernel

theorem props13_2202 : (graphEndpointDecision (level13.getD 2202 dflt) && connCheck (level13.getD 2202 dflt) &&
    !graphPlanarDecision (level13.getD 2202 dflt)) = true := by
  decide +kernel

theorem props13_2203 : (graphEndpointDecision (level13.getD 2203 dflt) && connCheck (level13.getD 2203 dflt) &&
    !graphPlanarDecision (level13.getD 2203 dflt)) = true := by
  decide +kernel

theorem props13_2204 : (graphEndpointDecision (level13.getD 2204 dflt) && connCheck (level13.getD 2204 dflt) &&
    !graphPlanarDecision (level13.getD 2204 dflt)) = true := by
  decide +kernel

theorem props13_2205 : (graphEndpointDecision (level13.getD 2205 dflt) && connCheck (level13.getD 2205 dflt) &&
    !graphPlanarDecision (level13.getD 2205 dflt)) = true := by
  decide +kernel

theorem props13_2206 : (graphEndpointDecision (level13.getD 2206 dflt) && connCheck (level13.getD 2206 dflt) &&
    !graphPlanarDecision (level13.getD 2206 dflt)) = true := by
  decide +kernel

theorem props13_2207 : (graphEndpointDecision (level13.getD 2207 dflt) && connCheck (level13.getD 2207 dflt) &&
    !graphPlanarDecision (level13.getD 2207 dflt)) = true := by
  decide +kernel

theorem props13_2208 : (graphEndpointDecision (level13.getD 2208 dflt) && connCheck (level13.getD 2208 dflt) &&
    !graphPlanarDecision (level13.getD 2208 dflt)) = true := by
  decide +kernel

theorem props13_2209 : (graphEndpointDecision (level13.getD 2209 dflt) && connCheck (level13.getD 2209 dflt) &&
    !graphPlanarDecision (level13.getD 2209 dflt)) = true := by
  decide +kernel

theorem props13_chunk220 : ∀ i ∈ List.range' 2200 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 2200 ∨ i = 2201 ∨ i = 2202 ∨ i = 2203 ∨ i = 2204 ∨ i = 2205 ∨ i = 2206 ∨ i = 2207 ∨ i = 2208 ∨ i = 2209 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_2200, props13_2201, props13_2202, props13_2203, props13_2204, props13_2205, props13_2206, props13_2207, props13_2208, props13_2209]

end SymPlGH.Paper.Census
