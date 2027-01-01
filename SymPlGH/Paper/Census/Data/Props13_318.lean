module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_3180 : (graphEndpointDecision (level13.getD 3180 dflt) && connCheck (level13.getD 3180 dflt) &&
    !graphPlanarDecision (level13.getD 3180 dflt)) = true := by
  decide +kernel

theorem props13_3181 : (graphEndpointDecision (level13.getD 3181 dflt) && connCheck (level13.getD 3181 dflt) &&
    !graphPlanarDecision (level13.getD 3181 dflt)) = true := by
  decide +kernel

theorem props13_3182 : (graphEndpointDecision (level13.getD 3182 dflt) && connCheck (level13.getD 3182 dflt) &&
    !graphPlanarDecision (level13.getD 3182 dflt)) = true := by
  decide +kernel

theorem props13_3183 : (graphEndpointDecision (level13.getD 3183 dflt) && connCheck (level13.getD 3183 dflt) &&
    !graphPlanarDecision (level13.getD 3183 dflt)) = true := by
  decide +kernel

theorem props13_3184 : (graphEndpointDecision (level13.getD 3184 dflt) && connCheck (level13.getD 3184 dflt) &&
    !graphPlanarDecision (level13.getD 3184 dflt)) = true := by
  decide +kernel

theorem props13_3185 : (graphEndpointDecision (level13.getD 3185 dflt) && connCheck (level13.getD 3185 dflt) &&
    !graphPlanarDecision (level13.getD 3185 dflt)) = true := by
  decide +kernel

theorem props13_3186 : (graphEndpointDecision (level13.getD 3186 dflt) && connCheck (level13.getD 3186 dflt) &&
    !graphPlanarDecision (level13.getD 3186 dflt)) = true := by
  decide +kernel

theorem props13_3187 : (graphEndpointDecision (level13.getD 3187 dflt) && connCheck (level13.getD 3187 dflt) &&
    !graphPlanarDecision (level13.getD 3187 dflt)) = true := by
  decide +kernel

theorem props13_3188 : (graphEndpointDecision (level13.getD 3188 dflt) && connCheck (level13.getD 3188 dflt) &&
    !graphPlanarDecision (level13.getD 3188 dflt)) = true := by
  decide +kernel

theorem props13_3189 : (graphEndpointDecision (level13.getD 3189 dflt) && connCheck (level13.getD 3189 dflt) &&
    !graphPlanarDecision (level13.getD 3189 dflt)) = true := by
  decide +kernel

theorem props13_chunk318 : ∀ i ∈ List.range' 3180 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 3180 ∨ i = 3181 ∨ i = 3182 ∨ i = 3183 ∨ i = 3184 ∨ i = 3185 ∨ i = 3186 ∨ i = 3187 ∨ i = 3188 ∨ i = 3189 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_3180, props13_3181, props13_3182, props13_3183, props13_3184, props13_3185, props13_3186, props13_3187, props13_3188, props13_3189]

end SymPlGH.Paper.Census
