module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_2190 : (graphEndpointDecision (level13.getD 2190 dflt) && connCheck (level13.getD 2190 dflt) &&
    !graphPlanarDecision (level13.getD 2190 dflt)) = true := by
  decide +kernel

theorem props13_2191 : (graphEndpointDecision (level13.getD 2191 dflt) && connCheck (level13.getD 2191 dflt) &&
    !graphPlanarDecision (level13.getD 2191 dflt)) = true := by
  decide +kernel

theorem props13_2192 : (graphEndpointDecision (level13.getD 2192 dflt) && connCheck (level13.getD 2192 dflt) &&
    !graphPlanarDecision (level13.getD 2192 dflt)) = true := by
  decide +kernel

theorem props13_2193 : (graphEndpointDecision (level13.getD 2193 dflt) && connCheck (level13.getD 2193 dflt) &&
    !graphPlanarDecision (level13.getD 2193 dflt)) = true := by
  decide +kernel

theorem props13_2194 : (graphEndpointDecision (level13.getD 2194 dflt) && connCheck (level13.getD 2194 dflt) &&
    !graphPlanarDecision (level13.getD 2194 dflt)) = true := by
  decide +kernel

theorem props13_2195 : (graphEndpointDecision (level13.getD 2195 dflt) && connCheck (level13.getD 2195 dflt) &&
    !graphPlanarDecision (level13.getD 2195 dflt)) = true := by
  decide +kernel

theorem props13_2196 : (graphEndpointDecision (level13.getD 2196 dflt) && connCheck (level13.getD 2196 dflt) &&
    !graphPlanarDecision (level13.getD 2196 dflt)) = true := by
  decide +kernel

theorem props13_2197 : (graphEndpointDecision (level13.getD 2197 dflt) && connCheck (level13.getD 2197 dflt) &&
    !graphPlanarDecision (level13.getD 2197 dflt)) = true := by
  decide +kernel

theorem props13_2198 : (graphEndpointDecision (level13.getD 2198 dflt) && connCheck (level13.getD 2198 dflt) &&
    !graphPlanarDecision (level13.getD 2198 dflt)) = true := by
  decide +kernel

theorem props13_2199 : (graphEndpointDecision (level13.getD 2199 dflt) && connCheck (level13.getD 2199 dflt) &&
    !graphPlanarDecision (level13.getD 2199 dflt)) = true := by
  decide +kernel

theorem props13_chunk219 : ∀ i ∈ List.range' 2190 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 2190 ∨ i = 2191 ∨ i = 2192 ∨ i = 2193 ∨ i = 2194 ∨ i = 2195 ∨ i = 2196 ∨ i = 2197 ∨ i = 2198 ∨ i = 2199 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_2190, props13_2191, props13_2192, props13_2193, props13_2194, props13_2195, props13_2196, props13_2197, props13_2198, props13_2199]

end SymPlGH.Paper.Census
