module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props12_140 : (graphEndpointDecision (level12.getD 140 dflt) && connCheck (level12.getD 140 dflt) &&
    !graphPlanarDecision (level12.getD 140 dflt)) = true := by
  decide +kernel

theorem props12_141 : (graphEndpointDecision (level12.getD 141 dflt) && connCheck (level12.getD 141 dflt) &&
    !graphPlanarDecision (level12.getD 141 dflt)) = true := by
  decide +kernel

theorem props12_142 : (graphEndpointDecision (level12.getD 142 dflt) && connCheck (level12.getD 142 dflt) &&
    !graphPlanarDecision (level12.getD 142 dflt)) = true := by
  decide +kernel

theorem props12_143 : (graphEndpointDecision (level12.getD 143 dflt) && connCheck (level12.getD 143 dflt) &&
    !graphPlanarDecision (level12.getD 143 dflt)) = true := by
  decide +kernel

theorem props12_144 : (graphEndpointDecision (level12.getD 144 dflt) && connCheck (level12.getD 144 dflt) &&
    !graphPlanarDecision (level12.getD 144 dflt)) = true := by
  decide +kernel

theorem props12_145 : (graphEndpointDecision (level12.getD 145 dflt) && connCheck (level12.getD 145 dflt) &&
    !graphPlanarDecision (level12.getD 145 dflt)) = true := by
  decide +kernel

theorem props12_146 : (graphEndpointDecision (level12.getD 146 dflt) && connCheck (level12.getD 146 dflt) &&
    !graphPlanarDecision (level12.getD 146 dflt)) = true := by
  decide +kernel

theorem props12_147 : (graphEndpointDecision (level12.getD 147 dflt) && connCheck (level12.getD 147 dflt) &&
    !graphPlanarDecision (level12.getD 147 dflt)) = true := by
  decide +kernel

theorem props12_148 : (graphEndpointDecision (level12.getD 148 dflt) && connCheck (level12.getD 148 dflt) &&
    !graphPlanarDecision (level12.getD 148 dflt)) = true := by
  decide +kernel

theorem props12_149 : (graphEndpointDecision (level12.getD 149 dflt) && connCheck (level12.getD 149 dflt) &&
    !graphPlanarDecision (level12.getD 149 dflt)) = true := by
  decide +kernel

theorem props12_chunk14 : ∀ i ∈ List.range' 140 10, (graphEndpointDecision (level12.getD i dflt) && connCheck (level12.getD i dflt) &&
    !graphPlanarDecision (level12.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 140 ∨ i = 141 ∨ i = 142 ∨ i = 143 ∨ i = 144 ∨ i = 145 ∨ i = 146 ∨ i = 147 ∨ i = 148 ∨ i = 149 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props12_140, props12_141, props12_142, props12_143, props12_144, props12_145, props12_146, props12_147, props12_148, props12_149]

end SymPlGH.Paper.Census
