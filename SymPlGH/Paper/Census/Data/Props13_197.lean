module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_1970 : (graphEndpointDecision (level13.getD 1970 dflt) && connCheck (level13.getD 1970 dflt) &&
    !graphPlanarDecision (level13.getD 1970 dflt)) = true := by
  decide +kernel

theorem props13_1971 : (graphEndpointDecision (level13.getD 1971 dflt) && connCheck (level13.getD 1971 dflt) &&
    !graphPlanarDecision (level13.getD 1971 dflt)) = true := by
  decide +kernel

theorem props13_1972 : (graphEndpointDecision (level13.getD 1972 dflt) && connCheck (level13.getD 1972 dflt) &&
    !graphPlanarDecision (level13.getD 1972 dflt)) = true := by
  decide +kernel

theorem props13_1973 : (graphEndpointDecision (level13.getD 1973 dflt) && connCheck (level13.getD 1973 dflt) &&
    !graphPlanarDecision (level13.getD 1973 dflt)) = true := by
  decide +kernel

theorem props13_1974 : (graphEndpointDecision (level13.getD 1974 dflt) && connCheck (level13.getD 1974 dflt) &&
    !graphPlanarDecision (level13.getD 1974 dflt)) = true := by
  decide +kernel

theorem props13_1975 : (graphEndpointDecision (level13.getD 1975 dflt) && connCheck (level13.getD 1975 dflt) &&
    !graphPlanarDecision (level13.getD 1975 dflt)) = true := by
  decide +kernel

theorem props13_1976 : (graphEndpointDecision (level13.getD 1976 dflt) && connCheck (level13.getD 1976 dflt) &&
    !graphPlanarDecision (level13.getD 1976 dflt)) = true := by
  decide +kernel

theorem props13_1977 : (graphEndpointDecision (level13.getD 1977 dflt) && connCheck (level13.getD 1977 dflt) &&
    !graphPlanarDecision (level13.getD 1977 dflt)) = true := by
  decide +kernel

theorem props13_1978 : (graphEndpointDecision (level13.getD 1978 dflt) && connCheck (level13.getD 1978 dflt) &&
    !graphPlanarDecision (level13.getD 1978 dflt)) = true := by
  decide +kernel

theorem props13_1979 : (graphEndpointDecision (level13.getD 1979 dflt) && connCheck (level13.getD 1979 dflt) &&
    !graphPlanarDecision (level13.getD 1979 dflt)) = true := by
  decide +kernel

theorem props13_chunk197 : ∀ i ∈ List.range' 1970 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 1970 ∨ i = 1971 ∨ i = 1972 ∨ i = 1973 ∨ i = 1974 ∨ i = 1975 ∨ i = 1976 ∨ i = 1977 ∨ i = 1978 ∨ i = 1979 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_1970, props13_1971, props13_1972, props13_1973, props13_1974, props13_1975, props13_1976, props13_1977, props13_1978, props13_1979]

end SymPlGH.Paper.Census
