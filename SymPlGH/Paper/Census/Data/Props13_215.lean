module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_2150 : (graphEndpointDecision (level13.getD 2150 dflt) && connCheck (level13.getD 2150 dflt) &&
    !graphPlanarDecision (level13.getD 2150 dflt)) = true := by
  decide +kernel

theorem props13_2151 : (graphEndpointDecision (level13.getD 2151 dflt) && connCheck (level13.getD 2151 dflt) &&
    !graphPlanarDecision (level13.getD 2151 dflt)) = true := by
  decide +kernel

theorem props13_2152 : (graphEndpointDecision (level13.getD 2152 dflt) && connCheck (level13.getD 2152 dflt) &&
    !graphPlanarDecision (level13.getD 2152 dflt)) = true := by
  decide +kernel

theorem props13_2153 : (graphEndpointDecision (level13.getD 2153 dflt) && connCheck (level13.getD 2153 dflt) &&
    !graphPlanarDecision (level13.getD 2153 dflt)) = true := by
  decide +kernel

theorem props13_2154 : (graphEndpointDecision (level13.getD 2154 dflt) && connCheck (level13.getD 2154 dflt) &&
    !graphPlanarDecision (level13.getD 2154 dflt)) = true := by
  decide +kernel

theorem props13_2155 : (graphEndpointDecision (level13.getD 2155 dflt) && connCheck (level13.getD 2155 dflt) &&
    !graphPlanarDecision (level13.getD 2155 dflt)) = true := by
  decide +kernel

theorem props13_2156 : (graphEndpointDecision (level13.getD 2156 dflt) && connCheck (level13.getD 2156 dflt) &&
    !graphPlanarDecision (level13.getD 2156 dflt)) = true := by
  decide +kernel

theorem props13_2157 : (graphEndpointDecision (level13.getD 2157 dflt) && connCheck (level13.getD 2157 dflt) &&
    !graphPlanarDecision (level13.getD 2157 dflt)) = true := by
  decide +kernel

theorem props13_2158 : (graphEndpointDecision (level13.getD 2158 dflt) && connCheck (level13.getD 2158 dflt) &&
    !graphPlanarDecision (level13.getD 2158 dflt)) = true := by
  decide +kernel

theorem props13_2159 : (graphEndpointDecision (level13.getD 2159 dflt) && connCheck (level13.getD 2159 dflt) &&
    !graphPlanarDecision (level13.getD 2159 dflt)) = true := by
  decide +kernel

theorem props13_chunk215 : ∀ i ∈ List.range' 2150 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 2150 ∨ i = 2151 ∨ i = 2152 ∨ i = 2153 ∨ i = 2154 ∨ i = 2155 ∨ i = 2156 ∨ i = 2157 ∨ i = 2158 ∨ i = 2159 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_2150, props13_2151, props13_2152, props13_2153, props13_2154, props13_2155, props13_2156, props13_2157, props13_2158, props13_2159]

end SymPlGH.Paper.Census
