module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_2100 : (graphEndpointDecision (level13.getD 2100 dflt) && connCheck (level13.getD 2100 dflt) &&
    !graphPlanarDecision (level13.getD 2100 dflt)) = true := by
  decide +kernel

theorem props13_2101 : (graphEndpointDecision (level13.getD 2101 dflt) && connCheck (level13.getD 2101 dflt) &&
    !graphPlanarDecision (level13.getD 2101 dflt)) = true := by
  decide +kernel

theorem props13_2102 : (graphEndpointDecision (level13.getD 2102 dflt) && connCheck (level13.getD 2102 dflt) &&
    !graphPlanarDecision (level13.getD 2102 dflt)) = true := by
  decide +kernel

theorem props13_2103 : (graphEndpointDecision (level13.getD 2103 dflt) && connCheck (level13.getD 2103 dflt) &&
    !graphPlanarDecision (level13.getD 2103 dflt)) = true := by
  decide +kernel

theorem props13_2104 : (graphEndpointDecision (level13.getD 2104 dflt) && connCheck (level13.getD 2104 dflt) &&
    !graphPlanarDecision (level13.getD 2104 dflt)) = true := by
  decide +kernel

theorem props13_2105 : (graphEndpointDecision (level13.getD 2105 dflt) && connCheck (level13.getD 2105 dflt) &&
    !graphPlanarDecision (level13.getD 2105 dflt)) = true := by
  decide +kernel

theorem props13_2106 : (graphEndpointDecision (level13.getD 2106 dflt) && connCheck (level13.getD 2106 dflt) &&
    !graphPlanarDecision (level13.getD 2106 dflt)) = true := by
  decide +kernel

theorem props13_2107 : (graphEndpointDecision (level13.getD 2107 dflt) && connCheck (level13.getD 2107 dflt) &&
    !graphPlanarDecision (level13.getD 2107 dflt)) = true := by
  decide +kernel

theorem props13_2108 : (graphEndpointDecision (level13.getD 2108 dflt) && connCheck (level13.getD 2108 dflt) &&
    !graphPlanarDecision (level13.getD 2108 dflt)) = true := by
  decide +kernel

theorem props13_2109 : (graphEndpointDecision (level13.getD 2109 dflt) && connCheck (level13.getD 2109 dflt) &&
    !graphPlanarDecision (level13.getD 2109 dflt)) = true := by
  decide +kernel

theorem props13_chunk210 : ∀ i ∈ List.range' 2100 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 2100 ∨ i = 2101 ∨ i = 2102 ∨ i = 2103 ∨ i = 2104 ∨ i = 2105 ∨ i = 2106 ∨ i = 2107 ∨ i = 2108 ∨ i = 2109 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_2100, props13_2101, props13_2102, props13_2103, props13_2104, props13_2105, props13_2106, props13_2107, props13_2108, props13_2109]

end SymPlGH.Paper.Census
