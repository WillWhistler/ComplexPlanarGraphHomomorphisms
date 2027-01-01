module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_2120 : (graphEndpointDecision (level13.getD 2120 dflt) && connCheck (level13.getD 2120 dflt) &&
    !graphPlanarDecision (level13.getD 2120 dflt)) = true := by
  decide +kernel

theorem props13_2121 : (graphEndpointDecision (level13.getD 2121 dflt) && connCheck (level13.getD 2121 dflt) &&
    !graphPlanarDecision (level13.getD 2121 dflt)) = true := by
  decide +kernel

theorem props13_2122 : (graphEndpointDecision (level13.getD 2122 dflt) && connCheck (level13.getD 2122 dflt) &&
    !graphPlanarDecision (level13.getD 2122 dflt)) = true := by
  decide +kernel

theorem props13_2123 : (graphEndpointDecision (level13.getD 2123 dflt) && connCheck (level13.getD 2123 dflt) &&
    !graphPlanarDecision (level13.getD 2123 dflt)) = true := by
  decide +kernel

theorem props13_2124 : (graphEndpointDecision (level13.getD 2124 dflt) && connCheck (level13.getD 2124 dflt) &&
    !graphPlanarDecision (level13.getD 2124 dflt)) = true := by
  decide +kernel

theorem props13_2125 : (graphEndpointDecision (level13.getD 2125 dflt) && connCheck (level13.getD 2125 dflt) &&
    !graphPlanarDecision (level13.getD 2125 dflt)) = true := by
  decide +kernel

theorem props13_2126 : (graphEndpointDecision (level13.getD 2126 dflt) && connCheck (level13.getD 2126 dflt) &&
    !graphPlanarDecision (level13.getD 2126 dflt)) = true := by
  decide +kernel

theorem props13_2127 : (graphEndpointDecision (level13.getD 2127 dflt) && connCheck (level13.getD 2127 dflt) &&
    !graphPlanarDecision (level13.getD 2127 dflt)) = true := by
  decide +kernel

theorem props13_2128 : (graphEndpointDecision (level13.getD 2128 dflt) && connCheck (level13.getD 2128 dflt) &&
    !graphPlanarDecision (level13.getD 2128 dflt)) = true := by
  decide +kernel

theorem props13_2129 : (graphEndpointDecision (level13.getD 2129 dflt) && connCheck (level13.getD 2129 dflt) &&
    !graphPlanarDecision (level13.getD 2129 dflt)) = true := by
  decide +kernel

theorem props13_chunk212 : ∀ i ∈ List.range' 2120 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 2120 ∨ i = 2121 ∨ i = 2122 ∨ i = 2123 ∨ i = 2124 ∨ i = 2125 ∨ i = 2126 ∨ i = 2127 ∨ i = 2128 ∨ i = 2129 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_2120, props13_2121, props13_2122, props13_2123, props13_2124, props13_2125, props13_2126, props13_2127, props13_2128, props13_2129]

end SymPlGH.Paper.Census
