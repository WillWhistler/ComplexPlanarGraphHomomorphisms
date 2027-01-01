module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_2060 : (graphEndpointDecision (level13.getD 2060 dflt) && connCheck (level13.getD 2060 dflt) &&
    !graphPlanarDecision (level13.getD 2060 dflt)) = true := by
  decide +kernel

theorem props13_2061 : (graphEndpointDecision (level13.getD 2061 dflt) && connCheck (level13.getD 2061 dflt) &&
    !graphPlanarDecision (level13.getD 2061 dflt)) = true := by
  decide +kernel

theorem props13_2062 : (graphEndpointDecision (level13.getD 2062 dflt) && connCheck (level13.getD 2062 dflt) &&
    !graphPlanarDecision (level13.getD 2062 dflt)) = true := by
  decide +kernel

theorem props13_2063 : (graphEndpointDecision (level13.getD 2063 dflt) && connCheck (level13.getD 2063 dflt) &&
    !graphPlanarDecision (level13.getD 2063 dflt)) = true := by
  decide +kernel

theorem props13_2064 : (graphEndpointDecision (level13.getD 2064 dflt) && connCheck (level13.getD 2064 dflt) &&
    !graphPlanarDecision (level13.getD 2064 dflt)) = true := by
  decide +kernel

theorem props13_2065 : (graphEndpointDecision (level13.getD 2065 dflt) && connCheck (level13.getD 2065 dflt) &&
    !graphPlanarDecision (level13.getD 2065 dflt)) = true := by
  decide +kernel

theorem props13_2066 : (graphEndpointDecision (level13.getD 2066 dflt) && connCheck (level13.getD 2066 dflt) &&
    !graphPlanarDecision (level13.getD 2066 dflt)) = true := by
  decide +kernel

theorem props13_2067 : (graphEndpointDecision (level13.getD 2067 dflt) && connCheck (level13.getD 2067 dflt) &&
    !graphPlanarDecision (level13.getD 2067 dflt)) = true := by
  decide +kernel

theorem props13_2068 : (graphEndpointDecision (level13.getD 2068 dflt) && connCheck (level13.getD 2068 dflt) &&
    !graphPlanarDecision (level13.getD 2068 dflt)) = true := by
  decide +kernel

theorem props13_2069 : (graphEndpointDecision (level13.getD 2069 dflt) && connCheck (level13.getD 2069 dflt) &&
    !graphPlanarDecision (level13.getD 2069 dflt)) = true := by
  decide +kernel

theorem props13_chunk206 : ∀ i ∈ List.range' 2060 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 2060 ∨ i = 2061 ∨ i = 2062 ∨ i = 2063 ∨ i = 2064 ∨ i = 2065 ∨ i = 2066 ∨ i = 2067 ∨ i = 2068 ∨ i = 2069 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_2060, props13_2061, props13_2062, props13_2063, props13_2064, props13_2065, props13_2066, props13_2067, props13_2068, props13_2069]

end SymPlGH.Paper.Census
