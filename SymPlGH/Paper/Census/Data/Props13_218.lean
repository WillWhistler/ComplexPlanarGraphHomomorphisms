module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_2180 : (graphEndpointDecision (level13.getD 2180 dflt) && connCheck (level13.getD 2180 dflt) &&
    !graphPlanarDecision (level13.getD 2180 dflt)) = true := by
  decide +kernel

theorem props13_2181 : (graphEndpointDecision (level13.getD 2181 dflt) && connCheck (level13.getD 2181 dflt) &&
    !graphPlanarDecision (level13.getD 2181 dflt)) = true := by
  decide +kernel

theorem props13_2182 : (graphEndpointDecision (level13.getD 2182 dflt) && connCheck (level13.getD 2182 dflt) &&
    !graphPlanarDecision (level13.getD 2182 dflt)) = true := by
  decide +kernel

theorem props13_2183 : (graphEndpointDecision (level13.getD 2183 dflt) && connCheck (level13.getD 2183 dflt) &&
    !graphPlanarDecision (level13.getD 2183 dflt)) = true := by
  decide +kernel

theorem props13_2184 : (graphEndpointDecision (level13.getD 2184 dflt) && connCheck (level13.getD 2184 dflt) &&
    !graphPlanarDecision (level13.getD 2184 dflt)) = true := by
  decide +kernel

theorem props13_2185 : (graphEndpointDecision (level13.getD 2185 dflt) && connCheck (level13.getD 2185 dflt) &&
    !graphPlanarDecision (level13.getD 2185 dflt)) = true := by
  decide +kernel

theorem props13_2186 : (graphEndpointDecision (level13.getD 2186 dflt) && connCheck (level13.getD 2186 dflt) &&
    !graphPlanarDecision (level13.getD 2186 dflt)) = true := by
  decide +kernel

theorem props13_2187 : (graphEndpointDecision (level13.getD 2187 dflt) && connCheck (level13.getD 2187 dflt) &&
    !graphPlanarDecision (level13.getD 2187 dflt)) = true := by
  decide +kernel

theorem props13_2188 : (graphEndpointDecision (level13.getD 2188 dflt) && connCheck (level13.getD 2188 dflt) &&
    !graphPlanarDecision (level13.getD 2188 dflt)) = true := by
  decide +kernel

theorem props13_2189 : (graphEndpointDecision (level13.getD 2189 dflt) && connCheck (level13.getD 2189 dflt) &&
    !graphPlanarDecision (level13.getD 2189 dflt)) = true := by
  decide +kernel

theorem props13_chunk218 : ∀ i ∈ List.range' 2180 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 2180 ∨ i = 2181 ∨ i = 2182 ∨ i = 2183 ∨ i = 2184 ∨ i = 2185 ∨ i = 2186 ∨ i = 2187 ∨ i = 2188 ∨ i = 2189 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_2180, props13_2181, props13_2182, props13_2183, props13_2184, props13_2185, props13_2186, props13_2187, props13_2188, props13_2189]

end SymPlGH.Paper.Census
