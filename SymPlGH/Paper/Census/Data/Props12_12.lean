module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props12_120 : (graphEndpointDecision (level12.getD 120 dflt) && connCheck (level12.getD 120 dflt) &&
    !graphPlanarDecision (level12.getD 120 dflt)) = true := by
  decide +kernel

theorem props12_121 : (graphEndpointDecision (level12.getD 121 dflt) && connCheck (level12.getD 121 dflt) &&
    !graphPlanarDecision (level12.getD 121 dflt)) = true := by
  decide +kernel

theorem props12_122 : (graphEndpointDecision (level12.getD 122 dflt) && connCheck (level12.getD 122 dflt) &&
    !graphPlanarDecision (level12.getD 122 dflt)) = true := by
  decide +kernel

theorem props12_123 : (graphEndpointDecision (level12.getD 123 dflt) && connCheck (level12.getD 123 dflt) &&
    !graphPlanarDecision (level12.getD 123 dflt)) = true := by
  decide +kernel

theorem props12_124 : (graphEndpointDecision (level12.getD 124 dflt) && connCheck (level12.getD 124 dflt) &&
    !graphPlanarDecision (level12.getD 124 dflt)) = true := by
  decide +kernel

theorem props12_125 : (graphEndpointDecision (level12.getD 125 dflt) && connCheck (level12.getD 125 dflt) &&
    !graphPlanarDecision (level12.getD 125 dflt)) = true := by
  decide +kernel

theorem props12_126 : (graphEndpointDecision (level12.getD 126 dflt) && connCheck (level12.getD 126 dflt) &&
    !graphPlanarDecision (level12.getD 126 dflt)) = true := by
  decide +kernel

theorem props12_127 : (graphEndpointDecision (level12.getD 127 dflt) && connCheck (level12.getD 127 dflt) &&
    !graphPlanarDecision (level12.getD 127 dflt)) = true := by
  decide +kernel

theorem props12_128 : (graphEndpointDecision (level12.getD 128 dflt) && connCheck (level12.getD 128 dflt) &&
    !graphPlanarDecision (level12.getD 128 dflt)) = true := by
  decide +kernel

theorem props12_129 : (graphEndpointDecision (level12.getD 129 dflt) && connCheck (level12.getD 129 dflt) &&
    !graphPlanarDecision (level12.getD 129 dflt)) = true := by
  decide +kernel

theorem props12_chunk12 : ∀ i ∈ List.range' 120 10, (graphEndpointDecision (level12.getD i dflt) && connCheck (level12.getD i dflt) &&
    !graphPlanarDecision (level12.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 120 ∨ i = 121 ∨ i = 122 ∨ i = 123 ∨ i = 124 ∨ i = 125 ∨ i = 126 ∨ i = 127 ∨ i = 128 ∨ i = 129 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props12_120, props12_121, props12_122, props12_123, props12_124, props12_125, props12_126, props12_127, props12_128, props12_129]

end SymPlGH.Paper.Census
