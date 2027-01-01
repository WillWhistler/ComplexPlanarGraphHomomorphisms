module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_2250 : (graphEndpointDecision (level13.getD 2250 dflt) && connCheck (level13.getD 2250 dflt) &&
    !graphPlanarDecision (level13.getD 2250 dflt)) = true := by
  decide +kernel

theorem props13_2251 : (graphEndpointDecision (level13.getD 2251 dflt) && connCheck (level13.getD 2251 dflt) &&
    !graphPlanarDecision (level13.getD 2251 dflt)) = true := by
  decide +kernel

theorem props13_2252 : (graphEndpointDecision (level13.getD 2252 dflt) && connCheck (level13.getD 2252 dflt) &&
    !graphPlanarDecision (level13.getD 2252 dflt)) = true := by
  decide +kernel

theorem props13_2253 : (graphEndpointDecision (level13.getD 2253 dflt) && connCheck (level13.getD 2253 dflt) &&
    !graphPlanarDecision (level13.getD 2253 dflt)) = true := by
  decide +kernel

theorem props13_2254 : (graphEndpointDecision (level13.getD 2254 dflt) && connCheck (level13.getD 2254 dflt) &&
    !graphPlanarDecision (level13.getD 2254 dflt)) = true := by
  decide +kernel

theorem props13_2255 : (graphEndpointDecision (level13.getD 2255 dflt) && connCheck (level13.getD 2255 dflt) &&
    !graphPlanarDecision (level13.getD 2255 dflt)) = true := by
  decide +kernel

theorem props13_2256 : (graphEndpointDecision (level13.getD 2256 dflt) && connCheck (level13.getD 2256 dflt) &&
    !graphPlanarDecision (level13.getD 2256 dflt)) = true := by
  decide +kernel

theorem props13_2257 : (graphEndpointDecision (level13.getD 2257 dflt) && connCheck (level13.getD 2257 dflt) &&
    !graphPlanarDecision (level13.getD 2257 dflt)) = true := by
  decide +kernel

theorem props13_2258 : (graphEndpointDecision (level13.getD 2258 dflt) && connCheck (level13.getD 2258 dflt) &&
    !graphPlanarDecision (level13.getD 2258 dflt)) = true := by
  decide +kernel

theorem props13_2259 : (graphEndpointDecision (level13.getD 2259 dflt) && connCheck (level13.getD 2259 dflt) &&
    !graphPlanarDecision (level13.getD 2259 dflt)) = true := by
  decide +kernel

theorem props13_chunk225 : ∀ i ∈ List.range' 2250 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 2250 ∨ i = 2251 ∨ i = 2252 ∨ i = 2253 ∨ i = 2254 ∨ i = 2255 ∨ i = 2256 ∨ i = 2257 ∨ i = 2258 ∨ i = 2259 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_2250, props13_2251, props13_2252, props13_2253, props13_2254, props13_2255, props13_2256, props13_2257, props13_2258, props13_2259]

end SymPlGH.Paper.Census
