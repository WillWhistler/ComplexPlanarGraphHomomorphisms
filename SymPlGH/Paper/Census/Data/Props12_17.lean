module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props12_170 : (graphEndpointDecision (level12.getD 170 dflt) && connCheck (level12.getD 170 dflt) &&
    !graphPlanarDecision (level12.getD 170 dflt)) = true := by
  decide +kernel

theorem props12_171 : (graphEndpointDecision (level12.getD 171 dflt) && connCheck (level12.getD 171 dflt) &&
    !graphPlanarDecision (level12.getD 171 dflt)) = true := by
  decide +kernel

theorem props12_172 : (graphEndpointDecision (level12.getD 172 dflt) && connCheck (level12.getD 172 dflt) &&
    !graphPlanarDecision (level12.getD 172 dflt)) = true := by
  decide +kernel

theorem props12_173 : (graphEndpointDecision (level12.getD 173 dflt) && connCheck (level12.getD 173 dflt) &&
    !graphPlanarDecision (level12.getD 173 dflt)) = true := by
  decide +kernel

theorem props12_174 : (graphEndpointDecision (level12.getD 174 dflt) && connCheck (level12.getD 174 dflt) &&
    !graphPlanarDecision (level12.getD 174 dflt)) = true := by
  decide +kernel

theorem props12_175 : (graphEndpointDecision (level12.getD 175 dflt) && connCheck (level12.getD 175 dflt) &&
    !graphPlanarDecision (level12.getD 175 dflt)) = true := by
  decide +kernel

theorem props12_176 : (graphEndpointDecision (level12.getD 176 dflt) && connCheck (level12.getD 176 dflt) &&
    !graphPlanarDecision (level12.getD 176 dflt)) = true := by
  decide +kernel

theorem props12_177 : (graphEndpointDecision (level12.getD 177 dflt) && connCheck (level12.getD 177 dflt) &&
    !graphPlanarDecision (level12.getD 177 dflt)) = true := by
  decide +kernel

theorem props12_178 : (graphEndpointDecision (level12.getD 178 dflt) && connCheck (level12.getD 178 dflt) &&
    !graphPlanarDecision (level12.getD 178 dflt)) = true := by
  decide +kernel

theorem props12_179 : (graphEndpointDecision (level12.getD 179 dflt) && connCheck (level12.getD 179 dflt) &&
    !graphPlanarDecision (level12.getD 179 dflt)) = true := by
  decide +kernel

theorem props12_chunk17 : ∀ i ∈ List.range' 170 10, (graphEndpointDecision (level12.getD i dflt) && connCheck (level12.getD i dflt) &&
    !graphPlanarDecision (level12.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 170 ∨ i = 171 ∨ i = 172 ∨ i = 173 ∨ i = 174 ∨ i = 175 ∨ i = 176 ∨ i = 177 ∨ i = 178 ∨ i = 179 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props12_170, props12_171, props12_172, props12_173, props12_174, props12_175, props12_176, props12_177, props12_178, props12_179]

end SymPlGH.Paper.Census
