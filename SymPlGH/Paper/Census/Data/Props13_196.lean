module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_1960 : (graphEndpointDecision (level13.getD 1960 dflt) && connCheck (level13.getD 1960 dflt) &&
    !graphPlanarDecision (level13.getD 1960 dflt)) = true := by
  decide +kernel

theorem props13_1961 : (graphEndpointDecision (level13.getD 1961 dflt) && connCheck (level13.getD 1961 dflt) &&
    !graphPlanarDecision (level13.getD 1961 dflt)) = true := by
  decide +kernel

theorem props13_1962 : (graphEndpointDecision (level13.getD 1962 dflt) && connCheck (level13.getD 1962 dflt) &&
    !graphPlanarDecision (level13.getD 1962 dflt)) = true := by
  decide +kernel

theorem props13_1963 : (graphEndpointDecision (level13.getD 1963 dflt) && connCheck (level13.getD 1963 dflt) &&
    !graphPlanarDecision (level13.getD 1963 dflt)) = true := by
  decide +kernel

theorem props13_1964 : (graphEndpointDecision (level13.getD 1964 dflt) && connCheck (level13.getD 1964 dflt) &&
    !graphPlanarDecision (level13.getD 1964 dflt)) = true := by
  decide +kernel

theorem props13_1965 : (graphEndpointDecision (level13.getD 1965 dflt) && connCheck (level13.getD 1965 dflt) &&
    !graphPlanarDecision (level13.getD 1965 dflt)) = true := by
  decide +kernel

theorem props13_1966 : (graphEndpointDecision (level13.getD 1966 dflt) && connCheck (level13.getD 1966 dflt) &&
    !graphPlanarDecision (level13.getD 1966 dflt)) = true := by
  decide +kernel

theorem props13_1967 : (graphEndpointDecision (level13.getD 1967 dflt) && connCheck (level13.getD 1967 dflt) &&
    !graphPlanarDecision (level13.getD 1967 dflt)) = true := by
  decide +kernel

theorem props13_1968 : (graphEndpointDecision (level13.getD 1968 dflt) && connCheck (level13.getD 1968 dflt) &&
    !graphPlanarDecision (level13.getD 1968 dflt)) = true := by
  decide +kernel

theorem props13_1969 : (graphEndpointDecision (level13.getD 1969 dflt) && connCheck (level13.getD 1969 dflt) &&
    !graphPlanarDecision (level13.getD 1969 dflt)) = true := by
  decide +kernel

theorem props13_chunk196 : ∀ i ∈ List.range' 1960 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 1960 ∨ i = 1961 ∨ i = 1962 ∨ i = 1963 ∨ i = 1964 ∨ i = 1965 ∨ i = 1966 ∨ i = 1967 ∨ i = 1968 ∨ i = 1969 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_1960, props13_1961, props13_1962, props13_1963, props13_1964, props13_1965, props13_1966, props13_1967, props13_1968, props13_1969]

end SymPlGH.Paper.Census
