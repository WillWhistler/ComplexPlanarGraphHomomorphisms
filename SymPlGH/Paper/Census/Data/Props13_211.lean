module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_2110 : (graphEndpointDecision (level13.getD 2110 dflt) && connCheck (level13.getD 2110 dflt) &&
    !graphPlanarDecision (level13.getD 2110 dflt)) = true := by
  decide +kernel

theorem props13_2111 : (graphEndpointDecision (level13.getD 2111 dflt) && connCheck (level13.getD 2111 dflt) &&
    !graphPlanarDecision (level13.getD 2111 dflt)) = true := by
  decide +kernel

theorem props13_2112 : (graphEndpointDecision (level13.getD 2112 dflt) && connCheck (level13.getD 2112 dflt) &&
    !graphPlanarDecision (level13.getD 2112 dflt)) = true := by
  decide +kernel

theorem props13_2113 : (graphEndpointDecision (level13.getD 2113 dflt) && connCheck (level13.getD 2113 dflt) &&
    !graphPlanarDecision (level13.getD 2113 dflt)) = true := by
  decide +kernel

theorem props13_2114 : (graphEndpointDecision (level13.getD 2114 dflt) && connCheck (level13.getD 2114 dflt) &&
    !graphPlanarDecision (level13.getD 2114 dflt)) = true := by
  decide +kernel

theorem props13_2115 : (graphEndpointDecision (level13.getD 2115 dflt) && connCheck (level13.getD 2115 dflt) &&
    !graphPlanarDecision (level13.getD 2115 dflt)) = true := by
  decide +kernel

theorem props13_2116 : (graphEndpointDecision (level13.getD 2116 dflt) && connCheck (level13.getD 2116 dflt) &&
    !graphPlanarDecision (level13.getD 2116 dflt)) = true := by
  decide +kernel

theorem props13_2117 : (graphEndpointDecision (level13.getD 2117 dflt) && connCheck (level13.getD 2117 dflt) &&
    !graphPlanarDecision (level13.getD 2117 dflt)) = true := by
  decide +kernel

theorem props13_2118 : (graphEndpointDecision (level13.getD 2118 dflt) && connCheck (level13.getD 2118 dflt) &&
    !graphPlanarDecision (level13.getD 2118 dflt)) = true := by
  decide +kernel

theorem props13_2119 : (graphEndpointDecision (level13.getD 2119 dflt) && connCheck (level13.getD 2119 dflt) &&
    !graphPlanarDecision (level13.getD 2119 dflt)) = true := by
  decide +kernel

theorem props13_chunk211 : ∀ i ∈ List.range' 2110 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 2110 ∨ i = 2111 ∨ i = 2112 ∨ i = 2113 ∨ i = 2114 ∨ i = 2115 ∨ i = 2116 ∨ i = 2117 ∨ i = 2118 ∨ i = 2119 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_2110, props13_2111, props13_2112, props13_2113, props13_2114, props13_2115, props13_2116, props13_2117, props13_2118, props13_2119]

end SymPlGH.Paper.Census
