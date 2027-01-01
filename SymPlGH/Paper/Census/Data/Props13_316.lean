module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_3160 : (graphEndpointDecision (level13.getD 3160 dflt) && connCheck (level13.getD 3160 dflt) &&
    !graphPlanarDecision (level13.getD 3160 dflt)) = true := by
  decide +kernel

theorem props13_3161 : (graphEndpointDecision (level13.getD 3161 dflt) && connCheck (level13.getD 3161 dflt) &&
    !graphPlanarDecision (level13.getD 3161 dflt)) = true := by
  decide +kernel

theorem props13_3162 : (graphEndpointDecision (level13.getD 3162 dflt) && connCheck (level13.getD 3162 dflt) &&
    !graphPlanarDecision (level13.getD 3162 dflt)) = true := by
  decide +kernel

theorem props13_3163 : (graphEndpointDecision (level13.getD 3163 dflt) && connCheck (level13.getD 3163 dflt) &&
    !graphPlanarDecision (level13.getD 3163 dflt)) = true := by
  decide +kernel

theorem props13_3164 : (graphEndpointDecision (level13.getD 3164 dflt) && connCheck (level13.getD 3164 dflt) &&
    !graphPlanarDecision (level13.getD 3164 dflt)) = true := by
  decide +kernel

theorem props13_3165 : (graphEndpointDecision (level13.getD 3165 dflt) && connCheck (level13.getD 3165 dflt) &&
    !graphPlanarDecision (level13.getD 3165 dflt)) = true := by
  decide +kernel

theorem props13_3166 : (graphEndpointDecision (level13.getD 3166 dflt) && connCheck (level13.getD 3166 dflt) &&
    !graphPlanarDecision (level13.getD 3166 dflt)) = true := by
  decide +kernel

theorem props13_3167 : (graphEndpointDecision (level13.getD 3167 dflt) && connCheck (level13.getD 3167 dflt) &&
    !graphPlanarDecision (level13.getD 3167 dflt)) = true := by
  decide +kernel

theorem props13_3168 : (graphEndpointDecision (level13.getD 3168 dflt) && connCheck (level13.getD 3168 dflt) &&
    !graphPlanarDecision (level13.getD 3168 dflt)) = true := by
  decide +kernel

theorem props13_3169 : (graphEndpointDecision (level13.getD 3169 dflt) && connCheck (level13.getD 3169 dflt) &&
    !graphPlanarDecision (level13.getD 3169 dflt)) = true := by
  decide +kernel

theorem props13_chunk316 : ∀ i ∈ List.range' 3160 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 3160 ∨ i = 3161 ∨ i = 3162 ∨ i = 3163 ∨ i = 3164 ∨ i = 3165 ∨ i = 3166 ∨ i = 3167 ∨ i = 3168 ∨ i = 3169 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_3160, props13_3161, props13_3162, props13_3163, props13_3164, props13_3165, props13_3166, props13_3167, props13_3168, props13_3169]

end SymPlGH.Paper.Census
