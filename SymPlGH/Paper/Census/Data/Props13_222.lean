module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_2220 : (graphEndpointDecision (level13.getD 2220 dflt) && connCheck (level13.getD 2220 dflt) &&
    !graphPlanarDecision (level13.getD 2220 dflt)) = true := by
  decide +kernel

theorem props13_2221 : (graphEndpointDecision (level13.getD 2221 dflt) && connCheck (level13.getD 2221 dflt) &&
    !graphPlanarDecision (level13.getD 2221 dflt)) = true := by
  decide +kernel

theorem props13_2222 : (graphEndpointDecision (level13.getD 2222 dflt) && connCheck (level13.getD 2222 dflt) &&
    !graphPlanarDecision (level13.getD 2222 dflt)) = true := by
  decide +kernel

theorem props13_2223 : (graphEndpointDecision (level13.getD 2223 dflt) && connCheck (level13.getD 2223 dflt) &&
    !graphPlanarDecision (level13.getD 2223 dflt)) = true := by
  decide +kernel

theorem props13_2224 : (graphEndpointDecision (level13.getD 2224 dflt) && connCheck (level13.getD 2224 dflt) &&
    !graphPlanarDecision (level13.getD 2224 dflt)) = true := by
  decide +kernel

theorem props13_2225 : (graphEndpointDecision (level13.getD 2225 dflt) && connCheck (level13.getD 2225 dflt) &&
    !graphPlanarDecision (level13.getD 2225 dflt)) = true := by
  decide +kernel

theorem props13_2226 : (graphEndpointDecision (level13.getD 2226 dflt) && connCheck (level13.getD 2226 dflt) &&
    !graphPlanarDecision (level13.getD 2226 dflt)) = true := by
  decide +kernel

theorem props13_2227 : (graphEndpointDecision (level13.getD 2227 dflt) && connCheck (level13.getD 2227 dflt) &&
    !graphPlanarDecision (level13.getD 2227 dflt)) = true := by
  decide +kernel

theorem props13_2228 : (graphEndpointDecision (level13.getD 2228 dflt) && connCheck (level13.getD 2228 dflt) &&
    !graphPlanarDecision (level13.getD 2228 dflt)) = true := by
  decide +kernel

theorem props13_2229 : (graphEndpointDecision (level13.getD 2229 dflt) && connCheck (level13.getD 2229 dflt) &&
    !graphPlanarDecision (level13.getD 2229 dflt)) = true := by
  decide +kernel

theorem props13_chunk222 : ∀ i ∈ List.range' 2220 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 2220 ∨ i = 2221 ∨ i = 2222 ∨ i = 2223 ∨ i = 2224 ∨ i = 2225 ∨ i = 2226 ∨ i = 2227 ∨ i = 2228 ∨ i = 2229 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_2220, props13_2221, props13_2222, props13_2223, props13_2224, props13_2225, props13_2226, props13_2227, props13_2228, props13_2229]

end SymPlGH.Paper.Census
