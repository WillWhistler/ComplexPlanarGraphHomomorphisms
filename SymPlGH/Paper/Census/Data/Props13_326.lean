module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_3260 : (graphEndpointDecision (level13.getD 3260 dflt) && connCheck (level13.getD 3260 dflt) &&
    !graphPlanarDecision (level13.getD 3260 dflt)) = true := by
  decide +kernel

theorem props13_3261 : (graphEndpointDecision (level13.getD 3261 dflt) && connCheck (level13.getD 3261 dflt) &&
    !graphPlanarDecision (level13.getD 3261 dflt)) = true := by
  decide +kernel

theorem props13_3262 : (graphEndpointDecision (level13.getD 3262 dflt) && connCheck (level13.getD 3262 dflt) &&
    !graphPlanarDecision (level13.getD 3262 dflt)) = true := by
  decide +kernel

theorem props13_3263 : (graphEndpointDecision (level13.getD 3263 dflt) && connCheck (level13.getD 3263 dflt) &&
    !graphPlanarDecision (level13.getD 3263 dflt)) = true := by
  decide +kernel

theorem props13_3264 : (graphEndpointDecision (level13.getD 3264 dflt) && connCheck (level13.getD 3264 dflt) &&
    !graphPlanarDecision (level13.getD 3264 dflt)) = true := by
  decide +kernel

theorem props13_3265 : (graphEndpointDecision (level13.getD 3265 dflt) && connCheck (level13.getD 3265 dflt) &&
    !graphPlanarDecision (level13.getD 3265 dflt)) = true := by
  decide +kernel

theorem props13_3266 : (graphEndpointDecision (level13.getD 3266 dflt) && connCheck (level13.getD 3266 dflt) &&
    !graphPlanarDecision (level13.getD 3266 dflt)) = true := by
  decide +kernel

theorem props13_3267 : (graphEndpointDecision (level13.getD 3267 dflt) && connCheck (level13.getD 3267 dflt) &&
    !graphPlanarDecision (level13.getD 3267 dflt)) = true := by
  decide +kernel

theorem props13_3268 : (graphEndpointDecision (level13.getD 3268 dflt) && connCheck (level13.getD 3268 dflt) &&
    !graphPlanarDecision (level13.getD 3268 dflt)) = true := by
  decide +kernel

theorem props13_3269 : (graphEndpointDecision (level13.getD 3269 dflt) && connCheck (level13.getD 3269 dflt) &&
    !graphPlanarDecision (level13.getD 3269 dflt)) = true := by
  decide +kernel

theorem props13_chunk326 : ∀ i ∈ List.range' 3260 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 3260 ∨ i = 3261 ∨ i = 3262 ∨ i = 3263 ∨ i = 3264 ∨ i = 3265 ∨ i = 3266 ∨ i = 3267 ∨ i = 3268 ∨ i = 3269 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_3260, props13_3261, props13_3262, props13_3263, props13_3264, props13_3265, props13_3266, props13_3267, props13_3268, props13_3269]

end SymPlGH.Paper.Census
