module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_3150 : (graphEndpointDecision (level13.getD 3150 dflt) && connCheck (level13.getD 3150 dflt) &&
    !graphPlanarDecision (level13.getD 3150 dflt)) = true := by
  decide +kernel

theorem props13_3151 : (graphEndpointDecision (level13.getD 3151 dflt) && connCheck (level13.getD 3151 dflt) &&
    !graphPlanarDecision (level13.getD 3151 dflt)) = true := by
  decide +kernel

theorem props13_3152 : (graphEndpointDecision (level13.getD 3152 dflt) && connCheck (level13.getD 3152 dflt) &&
    !graphPlanarDecision (level13.getD 3152 dflt)) = true := by
  decide +kernel

theorem props13_3153 : (graphEndpointDecision (level13.getD 3153 dflt) && connCheck (level13.getD 3153 dflt) &&
    !graphPlanarDecision (level13.getD 3153 dflt)) = true := by
  decide +kernel

theorem props13_3154 : (graphEndpointDecision (level13.getD 3154 dflt) && connCheck (level13.getD 3154 dflt) &&
    !graphPlanarDecision (level13.getD 3154 dflt)) = true := by
  decide +kernel

theorem props13_3155 : (graphEndpointDecision (level13.getD 3155 dflt) && connCheck (level13.getD 3155 dflt) &&
    !graphPlanarDecision (level13.getD 3155 dflt)) = true := by
  decide +kernel

theorem props13_3156 : (graphEndpointDecision (level13.getD 3156 dflt) && connCheck (level13.getD 3156 dflt) &&
    !graphPlanarDecision (level13.getD 3156 dflt)) = true := by
  decide +kernel

theorem props13_3157 : (graphEndpointDecision (level13.getD 3157 dflt) && connCheck (level13.getD 3157 dflt) &&
    !graphPlanarDecision (level13.getD 3157 dflt)) = true := by
  decide +kernel

theorem props13_3158 : (graphEndpointDecision (level13.getD 3158 dflt) && connCheck (level13.getD 3158 dflt) &&
    !graphPlanarDecision (level13.getD 3158 dflt)) = true := by
  decide +kernel

theorem props13_3159 : (graphEndpointDecision (level13.getD 3159 dflt) && connCheck (level13.getD 3159 dflt) &&
    !graphPlanarDecision (level13.getD 3159 dflt)) = true := by
  decide +kernel

theorem props13_chunk315 : ∀ i ∈ List.range' 3150 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 3150 ∨ i = 3151 ∨ i = 3152 ∨ i = 3153 ∨ i = 3154 ∨ i = 3155 ∨ i = 3156 ∨ i = 3157 ∨ i = 3158 ∨ i = 3159 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_3150, props13_3151, props13_3152, props13_3153, props13_3154, props13_3155, props13_3156, props13_3157, props13_3158, props13_3159]

end SymPlGH.Paper.Census
