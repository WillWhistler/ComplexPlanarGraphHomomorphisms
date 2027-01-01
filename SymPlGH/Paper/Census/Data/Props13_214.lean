module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_2140 : (graphEndpointDecision (level13.getD 2140 dflt) && connCheck (level13.getD 2140 dflt) &&
    !graphPlanarDecision (level13.getD 2140 dflt)) = true := by
  decide +kernel

theorem props13_2141 : (graphEndpointDecision (level13.getD 2141 dflt) && connCheck (level13.getD 2141 dflt) &&
    !graphPlanarDecision (level13.getD 2141 dflt)) = true := by
  decide +kernel

theorem props13_2142 : (graphEndpointDecision (level13.getD 2142 dflt) && connCheck (level13.getD 2142 dflt) &&
    !graphPlanarDecision (level13.getD 2142 dflt)) = true := by
  decide +kernel

theorem props13_2143 : (graphEndpointDecision (level13.getD 2143 dflt) && connCheck (level13.getD 2143 dflt) &&
    !graphPlanarDecision (level13.getD 2143 dflt)) = true := by
  decide +kernel

theorem props13_2144 : (graphEndpointDecision (level13.getD 2144 dflt) && connCheck (level13.getD 2144 dflt) &&
    !graphPlanarDecision (level13.getD 2144 dflt)) = true := by
  decide +kernel

theorem props13_2145 : (graphEndpointDecision (level13.getD 2145 dflt) && connCheck (level13.getD 2145 dflt) &&
    !graphPlanarDecision (level13.getD 2145 dflt)) = true := by
  decide +kernel

theorem props13_2146 : (graphEndpointDecision (level13.getD 2146 dflt) && connCheck (level13.getD 2146 dflt) &&
    !graphPlanarDecision (level13.getD 2146 dflt)) = true := by
  decide +kernel

theorem props13_2147 : (graphEndpointDecision (level13.getD 2147 dflt) && connCheck (level13.getD 2147 dflt) &&
    !graphPlanarDecision (level13.getD 2147 dflt)) = true := by
  decide +kernel

theorem props13_2148 : (graphEndpointDecision (level13.getD 2148 dflt) && connCheck (level13.getD 2148 dflt) &&
    !graphPlanarDecision (level13.getD 2148 dflt)) = true := by
  decide +kernel

theorem props13_2149 : (graphEndpointDecision (level13.getD 2149 dflt) && connCheck (level13.getD 2149 dflt) &&
    !graphPlanarDecision (level13.getD 2149 dflt)) = true := by
  decide +kernel

theorem props13_chunk214 : ∀ i ∈ List.range' 2140 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 2140 ∨ i = 2141 ∨ i = 2142 ∨ i = 2143 ∨ i = 2144 ∨ i = 2145 ∨ i = 2146 ∨ i = 2147 ∨ i = 2148 ∨ i = 2149 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_2140, props13_2141, props13_2142, props13_2143, props13_2144, props13_2145, props13_2146, props13_2147, props13_2148, props13_2149]

end SymPlGH.Paper.Census
