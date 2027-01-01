module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_110 : (graphEndpointDecision (level13.getD 110 dflt) && connCheck (level13.getD 110 dflt) &&
    !graphPlanarDecision (level13.getD 110 dflt)) = true := by
  decide +kernel

theorem props13_111 : (graphEndpointDecision (level13.getD 111 dflt) && connCheck (level13.getD 111 dflt) &&
    !graphPlanarDecision (level13.getD 111 dflt)) = true := by
  decide +kernel

theorem props13_112 : (graphEndpointDecision (level13.getD 112 dflt) && connCheck (level13.getD 112 dflt) &&
    !graphPlanarDecision (level13.getD 112 dflt)) = true := by
  decide +kernel

theorem props13_113 : (graphEndpointDecision (level13.getD 113 dflt) && connCheck (level13.getD 113 dflt) &&
    !graphPlanarDecision (level13.getD 113 dflt)) = true := by
  decide +kernel

theorem props13_114 : (graphEndpointDecision (level13.getD 114 dflt) && connCheck (level13.getD 114 dflt) &&
    !graphPlanarDecision (level13.getD 114 dflt)) = true := by
  decide +kernel

theorem props13_115 : (graphEndpointDecision (level13.getD 115 dflt) && connCheck (level13.getD 115 dflt) &&
    !graphPlanarDecision (level13.getD 115 dflt)) = true := by
  decide +kernel

theorem props13_116 : (graphEndpointDecision (level13.getD 116 dflt) && connCheck (level13.getD 116 dflt) &&
    !graphPlanarDecision (level13.getD 116 dflt)) = true := by
  decide +kernel

theorem props13_117 : (graphEndpointDecision (level13.getD 117 dflt) && connCheck (level13.getD 117 dflt) &&
    !graphPlanarDecision (level13.getD 117 dflt)) = true := by
  decide +kernel

theorem props13_118 : (graphEndpointDecision (level13.getD 118 dflt) && connCheck (level13.getD 118 dflt) &&
    !graphPlanarDecision (level13.getD 118 dflt)) = true := by
  decide +kernel

theorem props13_119 : (graphEndpointDecision (level13.getD 119 dflt) && connCheck (level13.getD 119 dflt) &&
    !graphPlanarDecision (level13.getD 119 dflt)) = true := by
  decide +kernel

theorem props13_chunk11 : ∀ i ∈ List.range' 110 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 110 ∨ i = 111 ∨ i = 112 ∨ i = 113 ∨ i = 114 ∨ i = 115 ∨ i = 116 ∨ i = 117 ∨ i = 118 ∨ i = 119 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_110, props13_111, props13_112, props13_113, props13_114, props13_115, props13_116, props13_117, props13_118, props13_119]

end SymPlGH.Paper.Census
