module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props12_160 : (graphEndpointDecision (level12.getD 160 dflt) && connCheck (level12.getD 160 dflt) &&
    !graphPlanarDecision (level12.getD 160 dflt)) = true := by
  decide +kernel

theorem props12_161 : (graphEndpointDecision (level12.getD 161 dflt) && connCheck (level12.getD 161 dflt) &&
    !graphPlanarDecision (level12.getD 161 dflt)) = true := by
  decide +kernel

theorem props12_162 : (graphEndpointDecision (level12.getD 162 dflt) && connCheck (level12.getD 162 dflt) &&
    !graphPlanarDecision (level12.getD 162 dflt)) = true := by
  decide +kernel

theorem props12_163 : (graphEndpointDecision (level12.getD 163 dflt) && connCheck (level12.getD 163 dflt) &&
    !graphPlanarDecision (level12.getD 163 dflt)) = true := by
  decide +kernel

theorem props12_164 : (graphEndpointDecision (level12.getD 164 dflt) && connCheck (level12.getD 164 dflt) &&
    !graphPlanarDecision (level12.getD 164 dflt)) = true := by
  decide +kernel

theorem props12_165 : (graphEndpointDecision (level12.getD 165 dflt) && connCheck (level12.getD 165 dflt) &&
    !graphPlanarDecision (level12.getD 165 dflt)) = true := by
  decide +kernel

theorem props12_166 : (graphEndpointDecision (level12.getD 166 dflt) && connCheck (level12.getD 166 dflt) &&
    !graphPlanarDecision (level12.getD 166 dflt)) = true := by
  decide +kernel

theorem props12_167 : (graphEndpointDecision (level12.getD 167 dflt) && connCheck (level12.getD 167 dflt) &&
    !graphPlanarDecision (level12.getD 167 dflt)) = true := by
  decide +kernel

theorem props12_168 : (graphEndpointDecision (level12.getD 168 dflt) && connCheck (level12.getD 168 dflt) &&
    !graphPlanarDecision (level12.getD 168 dflt)) = true := by
  decide +kernel

theorem props12_169 : (graphEndpointDecision (level12.getD 169 dflt) && connCheck (level12.getD 169 dflt) &&
    !graphPlanarDecision (level12.getD 169 dflt)) = true := by
  decide +kernel

theorem props12_chunk16 : ∀ i ∈ List.range' 160 10, (graphEndpointDecision (level12.getD i dflt) && connCheck (level12.getD i dflt) &&
    !graphPlanarDecision (level12.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 160 ∨ i = 161 ∨ i = 162 ∨ i = 163 ∨ i = 164 ∨ i = 165 ∨ i = 166 ∨ i = 167 ∨ i = 168 ∨ i = 169 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props12_160, props12_161, props12_162, props12_163, props12_164, props12_165, props12_166, props12_167, props12_168, props12_169]

end SymPlGH.Paper.Census
