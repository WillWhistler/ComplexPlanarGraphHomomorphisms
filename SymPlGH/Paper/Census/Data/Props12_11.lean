module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props12_110 : (graphEndpointDecision (level12.getD 110 dflt) && connCheck (level12.getD 110 dflt) &&
    !graphPlanarDecision (level12.getD 110 dflt)) = true := by
  decide +kernel

theorem props12_111 : (graphEndpointDecision (level12.getD 111 dflt) && connCheck (level12.getD 111 dflt) &&
    !graphPlanarDecision (level12.getD 111 dflt)) = true := by
  decide +kernel

theorem props12_112 : (graphEndpointDecision (level12.getD 112 dflt) && connCheck (level12.getD 112 dflt) &&
    !graphPlanarDecision (level12.getD 112 dflt)) = true := by
  decide +kernel

theorem props12_113 : (graphEndpointDecision (level12.getD 113 dflt) && connCheck (level12.getD 113 dflt) &&
    !graphPlanarDecision (level12.getD 113 dflt)) = true := by
  decide +kernel

theorem props12_114 : (graphEndpointDecision (level12.getD 114 dflt) && connCheck (level12.getD 114 dflt) &&
    !graphPlanarDecision (level12.getD 114 dflt)) = true := by
  decide +kernel

theorem props12_115 : (graphEndpointDecision (level12.getD 115 dflt) && connCheck (level12.getD 115 dflt) &&
    !graphPlanarDecision (level12.getD 115 dflt)) = true := by
  decide +kernel

theorem props12_116 : (graphEndpointDecision (level12.getD 116 dflt) && connCheck (level12.getD 116 dflt) &&
    !graphPlanarDecision (level12.getD 116 dflt)) = true := by
  decide +kernel

theorem props12_117 : (graphEndpointDecision (level12.getD 117 dflt) && connCheck (level12.getD 117 dflt) &&
    !graphPlanarDecision (level12.getD 117 dflt)) = true := by
  decide +kernel

theorem props12_118 : (graphEndpointDecision (level12.getD 118 dflt) && connCheck (level12.getD 118 dflt) &&
    !graphPlanarDecision (level12.getD 118 dflt)) = true := by
  decide +kernel

theorem props12_119 : (graphEndpointDecision (level12.getD 119 dflt) && connCheck (level12.getD 119 dflt) &&
    !graphPlanarDecision (level12.getD 119 dflt)) = true := by
  decide +kernel

theorem props12_chunk11 : ∀ i ∈ List.range' 110 10, (graphEndpointDecision (level12.getD i dflt) && connCheck (level12.getD i dflt) &&
    !graphPlanarDecision (level12.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 110 ∨ i = 111 ∨ i = 112 ∨ i = 113 ∨ i = 114 ∨ i = 115 ∨ i = 116 ∨ i = 117 ∨ i = 118 ∨ i = 119 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props12_110, props12_111, props12_112, props12_113, props12_114, props12_115, props12_116, props12_117, props12_118, props12_119]

end SymPlGH.Paper.Census
