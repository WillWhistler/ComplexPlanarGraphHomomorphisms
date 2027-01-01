module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props12_150 : (graphEndpointDecision (level12.getD 150 dflt) && connCheck (level12.getD 150 dflt) &&
    !graphPlanarDecision (level12.getD 150 dflt)) = true := by
  decide +kernel

theorem props12_151 : (graphEndpointDecision (level12.getD 151 dflt) && connCheck (level12.getD 151 dflt) &&
    !graphPlanarDecision (level12.getD 151 dflt)) = true := by
  decide +kernel

theorem props12_152 : (graphEndpointDecision (level12.getD 152 dflt) && connCheck (level12.getD 152 dflt) &&
    !graphPlanarDecision (level12.getD 152 dflt)) = true := by
  decide +kernel

theorem props12_153 : (graphEndpointDecision (level12.getD 153 dflt) && connCheck (level12.getD 153 dflt) &&
    !graphPlanarDecision (level12.getD 153 dflt)) = true := by
  decide +kernel

theorem props12_154 : (graphEndpointDecision (level12.getD 154 dflt) && connCheck (level12.getD 154 dflt) &&
    !graphPlanarDecision (level12.getD 154 dflt)) = true := by
  decide +kernel

theorem props12_155 : (graphEndpointDecision (level12.getD 155 dflt) && connCheck (level12.getD 155 dflt) &&
    !graphPlanarDecision (level12.getD 155 dflt)) = true := by
  decide +kernel

theorem props12_156 : (graphEndpointDecision (level12.getD 156 dflt) && connCheck (level12.getD 156 dflt) &&
    !graphPlanarDecision (level12.getD 156 dflt)) = true := by
  decide +kernel

theorem props12_157 : (graphEndpointDecision (level12.getD 157 dflt) && connCheck (level12.getD 157 dflt) &&
    !graphPlanarDecision (level12.getD 157 dflt)) = true := by
  decide +kernel

theorem props12_158 : (graphEndpointDecision (level12.getD 158 dflt) && connCheck (level12.getD 158 dflt) &&
    !graphPlanarDecision (level12.getD 158 dflt)) = true := by
  decide +kernel

theorem props12_159 : (graphEndpointDecision (level12.getD 159 dflt) && connCheck (level12.getD 159 dflt) &&
    !graphPlanarDecision (level12.getD 159 dflt)) = true := by
  decide +kernel

theorem props12_chunk15 : ∀ i ∈ List.range' 150 10, (graphEndpointDecision (level12.getD i dflt) && connCheck (level12.getD i dflt) &&
    !graphPlanarDecision (level12.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 150 ∨ i = 151 ∨ i = 152 ∨ i = 153 ∨ i = 154 ∨ i = 155 ∨ i = 156 ∨ i = 157 ∨ i = 158 ∨ i = 159 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props12_150, props12_151, props12_152, props12_153, props12_154, props12_155, props12_156, props12_157, props12_158, props12_159]

end SymPlGH.Paper.Census
