module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_3250 : (graphEndpointDecision (level13.getD 3250 dflt) && connCheck (level13.getD 3250 dflt) &&
    !graphPlanarDecision (level13.getD 3250 dflt)) = true := by
  decide +kernel

theorem props13_3251 : (graphEndpointDecision (level13.getD 3251 dflt) && connCheck (level13.getD 3251 dflt) &&
    !graphPlanarDecision (level13.getD 3251 dflt)) = true := by
  decide +kernel

theorem props13_3252 : (graphEndpointDecision (level13.getD 3252 dflt) && connCheck (level13.getD 3252 dflt) &&
    !graphPlanarDecision (level13.getD 3252 dflt)) = true := by
  decide +kernel

theorem props13_3253 : (graphEndpointDecision (level13.getD 3253 dflt) && connCheck (level13.getD 3253 dflt) &&
    !graphPlanarDecision (level13.getD 3253 dflt)) = true := by
  decide +kernel

theorem props13_3254 : (graphEndpointDecision (level13.getD 3254 dflt) && connCheck (level13.getD 3254 dflt) &&
    !graphPlanarDecision (level13.getD 3254 dflt)) = true := by
  decide +kernel

theorem props13_3255 : (graphEndpointDecision (level13.getD 3255 dflt) && connCheck (level13.getD 3255 dflt) &&
    !graphPlanarDecision (level13.getD 3255 dflt)) = true := by
  decide +kernel

theorem props13_3256 : (graphEndpointDecision (level13.getD 3256 dflt) && connCheck (level13.getD 3256 dflt) &&
    !graphPlanarDecision (level13.getD 3256 dflt)) = true := by
  decide +kernel

theorem props13_3257 : (graphEndpointDecision (level13.getD 3257 dflt) && connCheck (level13.getD 3257 dflt) &&
    !graphPlanarDecision (level13.getD 3257 dflt)) = true := by
  decide +kernel

theorem props13_3258 : (graphEndpointDecision (level13.getD 3258 dflt) && connCheck (level13.getD 3258 dflt) &&
    !graphPlanarDecision (level13.getD 3258 dflt)) = true := by
  decide +kernel

theorem props13_3259 : (graphEndpointDecision (level13.getD 3259 dflt) && connCheck (level13.getD 3259 dflt) &&
    !graphPlanarDecision (level13.getD 3259 dflt)) = true := by
  decide +kernel

theorem props13_chunk325 : ∀ i ∈ List.range' 3250 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 3250 ∨ i = 3251 ∨ i = 3252 ∨ i = 3253 ∨ i = 3254 ∨ i = 3255 ∨ i = 3256 ∨ i = 3257 ∨ i = 3258 ∨ i = 3259 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_3250, props13_3251, props13_3252, props13_3253, props13_3254, props13_3255, props13_3256, props13_3257, props13_3258, props13_3259]

end SymPlGH.Paper.Census
