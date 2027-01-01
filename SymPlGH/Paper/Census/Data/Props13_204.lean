module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_2040 : (graphEndpointDecision (level13.getD 2040 dflt) && connCheck (level13.getD 2040 dflt) &&
    !graphPlanarDecision (level13.getD 2040 dflt)) = true := by
  decide +kernel

theorem props13_2041 : (graphEndpointDecision (level13.getD 2041 dflt) && connCheck (level13.getD 2041 dflt) &&
    !graphPlanarDecision (level13.getD 2041 dflt)) = true := by
  decide +kernel

theorem props13_2042 : (graphEndpointDecision (level13.getD 2042 dflt) && connCheck (level13.getD 2042 dflt) &&
    !graphPlanarDecision (level13.getD 2042 dflt)) = true := by
  decide +kernel

theorem props13_2043 : (graphEndpointDecision (level13.getD 2043 dflt) && connCheck (level13.getD 2043 dflt) &&
    !graphPlanarDecision (level13.getD 2043 dflt)) = true := by
  decide +kernel

theorem props13_2044 : (graphEndpointDecision (level13.getD 2044 dflt) && connCheck (level13.getD 2044 dflt) &&
    !graphPlanarDecision (level13.getD 2044 dflt)) = true := by
  decide +kernel

theorem props13_2045 : (graphEndpointDecision (level13.getD 2045 dflt) && connCheck (level13.getD 2045 dflt) &&
    !graphPlanarDecision (level13.getD 2045 dflt)) = true := by
  decide +kernel

theorem props13_2046 : (graphEndpointDecision (level13.getD 2046 dflt) && connCheck (level13.getD 2046 dflt) &&
    !graphPlanarDecision (level13.getD 2046 dflt)) = true := by
  decide +kernel

theorem props13_2047 : (graphEndpointDecision (level13.getD 2047 dflt) && connCheck (level13.getD 2047 dflt) &&
    !graphPlanarDecision (level13.getD 2047 dflt)) = true := by
  decide +kernel

theorem props13_2048 : (graphEndpointDecision (level13.getD 2048 dflt) && connCheck (level13.getD 2048 dflt) &&
    !graphPlanarDecision (level13.getD 2048 dflt)) = true := by
  decide +kernel

theorem props13_2049 : (graphEndpointDecision (level13.getD 2049 dflt) && connCheck (level13.getD 2049 dflt) &&
    !graphPlanarDecision (level13.getD 2049 dflt)) = true := by
  decide +kernel

theorem props13_chunk204 : ∀ i ∈ List.range' 2040 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 2040 ∨ i = 2041 ∨ i = 2042 ∨ i = 2043 ∨ i = 2044 ∨ i = 2045 ∨ i = 2046 ∨ i = 2047 ∨ i = 2048 ∨ i = 2049 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_2040, props13_2041, props13_2042, props13_2043, props13_2044, props13_2045, props13_2046, props13_2047, props13_2048, props13_2049]

end SymPlGH.Paper.Census
