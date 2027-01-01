module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_2210 : (graphEndpointDecision (level13.getD 2210 dflt) && connCheck (level13.getD 2210 dflt) &&
    !graphPlanarDecision (level13.getD 2210 dflt)) = true := by
  decide +kernel

theorem props13_2211 : (graphEndpointDecision (level13.getD 2211 dflt) && connCheck (level13.getD 2211 dflt) &&
    !graphPlanarDecision (level13.getD 2211 dflt)) = true := by
  decide +kernel

theorem props13_2212 : (graphEndpointDecision (level13.getD 2212 dflt) && connCheck (level13.getD 2212 dflt) &&
    !graphPlanarDecision (level13.getD 2212 dflt)) = true := by
  decide +kernel

theorem props13_2213 : (graphEndpointDecision (level13.getD 2213 dflt) && connCheck (level13.getD 2213 dflt) &&
    !graphPlanarDecision (level13.getD 2213 dflt)) = true := by
  decide +kernel

theorem props13_2214 : (graphEndpointDecision (level13.getD 2214 dflt) && connCheck (level13.getD 2214 dflt) &&
    !graphPlanarDecision (level13.getD 2214 dflt)) = true := by
  decide +kernel

theorem props13_2215 : (graphEndpointDecision (level13.getD 2215 dflt) && connCheck (level13.getD 2215 dflt) &&
    !graphPlanarDecision (level13.getD 2215 dflt)) = true := by
  decide +kernel

theorem props13_2216 : (graphEndpointDecision (level13.getD 2216 dflt) && connCheck (level13.getD 2216 dflt) &&
    !graphPlanarDecision (level13.getD 2216 dflt)) = true := by
  decide +kernel

theorem props13_2217 : (graphEndpointDecision (level13.getD 2217 dflt) && connCheck (level13.getD 2217 dflt) &&
    !graphPlanarDecision (level13.getD 2217 dflt)) = true := by
  decide +kernel

theorem props13_2218 : (graphEndpointDecision (level13.getD 2218 dflt) && connCheck (level13.getD 2218 dflt) &&
    !graphPlanarDecision (level13.getD 2218 dflt)) = true := by
  decide +kernel

theorem props13_2219 : (graphEndpointDecision (level13.getD 2219 dflt) && connCheck (level13.getD 2219 dflt) &&
    !graphPlanarDecision (level13.getD 2219 dflt)) = true := by
  decide +kernel

theorem props13_chunk221 : ∀ i ∈ List.range' 2210 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 2210 ∨ i = 2211 ∨ i = 2212 ∨ i = 2213 ∨ i = 2214 ∨ i = 2215 ∨ i = 2216 ∨ i = 2217 ∨ i = 2218 ∨ i = 2219 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_2210, props13_2211, props13_2212, props13_2213, props13_2214, props13_2215, props13_2216, props13_2217, props13_2218, props13_2219]

end SymPlGH.Paper.Census
