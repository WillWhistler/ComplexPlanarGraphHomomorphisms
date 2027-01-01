module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_2160 : (graphEndpointDecision (level13.getD 2160 dflt) && connCheck (level13.getD 2160 dflt) &&
    !graphPlanarDecision (level13.getD 2160 dflt)) = true := by
  decide +kernel

theorem props13_2161 : (graphEndpointDecision (level13.getD 2161 dflt) && connCheck (level13.getD 2161 dflt) &&
    !graphPlanarDecision (level13.getD 2161 dflt)) = true := by
  decide +kernel

theorem props13_2162 : (graphEndpointDecision (level13.getD 2162 dflt) && connCheck (level13.getD 2162 dflt) &&
    !graphPlanarDecision (level13.getD 2162 dflt)) = true := by
  decide +kernel

theorem props13_2163 : (graphEndpointDecision (level13.getD 2163 dflt) && connCheck (level13.getD 2163 dflt) &&
    !graphPlanarDecision (level13.getD 2163 dflt)) = true := by
  decide +kernel

theorem props13_2164 : (graphEndpointDecision (level13.getD 2164 dflt) && connCheck (level13.getD 2164 dflt) &&
    !graphPlanarDecision (level13.getD 2164 dflt)) = true := by
  decide +kernel

theorem props13_2165 : (graphEndpointDecision (level13.getD 2165 dflt) && connCheck (level13.getD 2165 dflt) &&
    !graphPlanarDecision (level13.getD 2165 dflt)) = true := by
  decide +kernel

theorem props13_2166 : (graphEndpointDecision (level13.getD 2166 dflt) && connCheck (level13.getD 2166 dflt) &&
    !graphPlanarDecision (level13.getD 2166 dflt)) = true := by
  decide +kernel

theorem props13_2167 : (graphEndpointDecision (level13.getD 2167 dflt) && connCheck (level13.getD 2167 dflt) &&
    !graphPlanarDecision (level13.getD 2167 dflt)) = true := by
  decide +kernel

theorem props13_2168 : (graphEndpointDecision (level13.getD 2168 dflt) && connCheck (level13.getD 2168 dflt) &&
    !graphPlanarDecision (level13.getD 2168 dflt)) = true := by
  decide +kernel

theorem props13_2169 : (graphEndpointDecision (level13.getD 2169 dflt) && connCheck (level13.getD 2169 dflt) &&
    !graphPlanarDecision (level13.getD 2169 dflt)) = true := by
  decide +kernel

theorem props13_chunk216 : ∀ i ∈ List.range' 2160 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 2160 ∨ i = 2161 ∨ i = 2162 ∨ i = 2163 ∨ i = 2164 ∨ i = 2165 ∨ i = 2166 ∨ i = 2167 ∨ i = 2168 ∨ i = 2169 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_2160, props13_2161, props13_2162, props13_2163, props13_2164, props13_2165, props13_2166, props13_2167, props13_2168, props13_2169]

end SymPlGH.Paper.Census
