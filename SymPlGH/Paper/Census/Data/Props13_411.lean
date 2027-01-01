module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_4110 : (graphEndpointDecision (level13.getD 4110 dflt) && connCheck (level13.getD 4110 dflt) &&
    !graphPlanarDecision (level13.getD 4110 dflt)) = true := by
  decide +kernel

theorem props13_4111 : (graphEndpointDecision (level13.getD 4111 dflt) && connCheck (level13.getD 4111 dflt) &&
    !graphPlanarDecision (level13.getD 4111 dflt)) = true := by
  decide +kernel

theorem props13_4112 : (graphEndpointDecision (level13.getD 4112 dflt) && connCheck (level13.getD 4112 dflt) &&
    !graphPlanarDecision (level13.getD 4112 dflt)) = true := by
  decide +kernel

theorem props13_4113 : (graphEndpointDecision (level13.getD 4113 dflt) && connCheck (level13.getD 4113 dflt) &&
    !graphPlanarDecision (level13.getD 4113 dflt)) = true := by
  decide +kernel

theorem props13_4114 : (graphEndpointDecision (level13.getD 4114 dflt) && connCheck (level13.getD 4114 dflt) &&
    !graphPlanarDecision (level13.getD 4114 dflt)) = true := by
  decide +kernel

theorem props13_4115 : (graphEndpointDecision (level13.getD 4115 dflt) && connCheck (level13.getD 4115 dflt) &&
    !graphPlanarDecision (level13.getD 4115 dflt)) = true := by
  decide +kernel

theorem props13_4116 : (graphEndpointDecision (level13.getD 4116 dflt) && connCheck (level13.getD 4116 dflt) &&
    !graphPlanarDecision (level13.getD 4116 dflt)) = true := by
  decide +kernel

theorem props13_4117 : (graphEndpointDecision (level13.getD 4117 dflt) && connCheck (level13.getD 4117 dflt) &&
    !graphPlanarDecision (level13.getD 4117 dflt)) = true := by
  decide +kernel

theorem props13_4118 : (graphEndpointDecision (level13.getD 4118 dflt) && connCheck (level13.getD 4118 dflt) &&
    !graphPlanarDecision (level13.getD 4118 dflt)) = true := by
  decide +kernel

theorem props13_4119 : (graphEndpointDecision (level13.getD 4119 dflt) && connCheck (level13.getD 4119 dflt) &&
    !graphPlanarDecision (level13.getD 4119 dflt)) = true := by
  decide +kernel

theorem props13_chunk411 : ∀ i ∈ List.range' 4110 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 4110 ∨ i = 4111 ∨ i = 4112 ∨ i = 4113 ∨ i = 4114 ∨ i = 4115 ∨ i = 4116 ∨ i = 4117 ∨ i = 4118 ∨ i = 4119 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_4110, props13_4111, props13_4112, props13_4113, props13_4114, props13_4115, props13_4116, props13_4117, props13_4118, props13_4119]

end SymPlGH.Paper.Census
