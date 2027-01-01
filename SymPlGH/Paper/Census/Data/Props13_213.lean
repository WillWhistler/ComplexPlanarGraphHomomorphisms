module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_2130 : (graphEndpointDecision (level13.getD 2130 dflt) && connCheck (level13.getD 2130 dflt) &&
    !graphPlanarDecision (level13.getD 2130 dflt)) = true := by
  decide +kernel

theorem props13_2131 : (graphEndpointDecision (level13.getD 2131 dflt) && connCheck (level13.getD 2131 dflt) &&
    !graphPlanarDecision (level13.getD 2131 dflt)) = true := by
  decide +kernel

theorem props13_2132 : (graphEndpointDecision (level13.getD 2132 dflt) && connCheck (level13.getD 2132 dflt) &&
    !graphPlanarDecision (level13.getD 2132 dflt)) = true := by
  decide +kernel

theorem props13_2133 : (graphEndpointDecision (level13.getD 2133 dflt) && connCheck (level13.getD 2133 dflt) &&
    !graphPlanarDecision (level13.getD 2133 dflt)) = true := by
  decide +kernel

theorem props13_2134 : (graphEndpointDecision (level13.getD 2134 dflt) && connCheck (level13.getD 2134 dflt) &&
    !graphPlanarDecision (level13.getD 2134 dflt)) = true := by
  decide +kernel

theorem props13_2135 : (graphEndpointDecision (level13.getD 2135 dflt) && connCheck (level13.getD 2135 dflt) &&
    !graphPlanarDecision (level13.getD 2135 dflt)) = true := by
  decide +kernel

theorem props13_2136 : (graphEndpointDecision (level13.getD 2136 dflt) && connCheck (level13.getD 2136 dflt) &&
    !graphPlanarDecision (level13.getD 2136 dflt)) = true := by
  decide +kernel

theorem props13_2137 : (graphEndpointDecision (level13.getD 2137 dflt) && connCheck (level13.getD 2137 dflt) &&
    !graphPlanarDecision (level13.getD 2137 dflt)) = true := by
  decide +kernel

theorem props13_2138 : (graphEndpointDecision (level13.getD 2138 dflt) && connCheck (level13.getD 2138 dflt) &&
    !graphPlanarDecision (level13.getD 2138 dflt)) = true := by
  decide +kernel

theorem props13_2139 : (graphEndpointDecision (level13.getD 2139 dflt) && connCheck (level13.getD 2139 dflt) &&
    !graphPlanarDecision (level13.getD 2139 dflt)) = true := by
  decide +kernel

theorem props13_chunk213 : ∀ i ∈ List.range' 2130 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 2130 ∨ i = 2131 ∨ i = 2132 ∨ i = 2133 ∨ i = 2134 ∨ i = 2135 ∨ i = 2136 ∨ i = 2137 ∨ i = 2138 ∨ i = 2139 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_2130, props13_2131, props13_2132, props13_2133, props13_2134, props13_2135, props13_2136, props13_2137, props13_2138, props13_2139]

end SymPlGH.Paper.Census
