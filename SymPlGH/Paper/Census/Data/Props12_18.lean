module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props12_180 : (graphEndpointDecision (level12.getD 180 dflt) && connCheck (level12.getD 180 dflt) &&
    !graphPlanarDecision (level12.getD 180 dflt)) = true := by
  decide +kernel

theorem props12_181 : (graphEndpointDecision (level12.getD 181 dflt) && connCheck (level12.getD 181 dflt) &&
    !graphPlanarDecision (level12.getD 181 dflt)) = true := by
  decide +kernel

theorem props12_182 : (graphEndpointDecision (level12.getD 182 dflt) && connCheck (level12.getD 182 dflt) &&
    !graphPlanarDecision (level12.getD 182 dflt)) = true := by
  decide +kernel

theorem props12_183 : (graphEndpointDecision (level12.getD 183 dflt) && connCheck (level12.getD 183 dflt) &&
    !graphPlanarDecision (level12.getD 183 dflt)) = true := by
  decide +kernel

theorem props12_184 : (graphEndpointDecision (level12.getD 184 dflt) && connCheck (level12.getD 184 dflt) &&
    !graphPlanarDecision (level12.getD 184 dflt)) = true := by
  decide +kernel

theorem props12_185 : (graphEndpointDecision (level12.getD 185 dflt) && connCheck (level12.getD 185 dflt) &&
    !graphPlanarDecision (level12.getD 185 dflt)) = true := by
  decide +kernel

theorem props12_186 : (graphEndpointDecision (level12.getD 186 dflt) && connCheck (level12.getD 186 dflt) &&
    !graphPlanarDecision (level12.getD 186 dflt)) = true := by
  decide +kernel

theorem props12_187 : (graphEndpointDecision (level12.getD 187 dflt) && connCheck (level12.getD 187 dflt) &&
    !graphPlanarDecision (level12.getD 187 dflt)) = true := by
  decide +kernel

theorem props12_188 : (graphEndpointDecision (level12.getD 188 dflt) && connCheck (level12.getD 188 dflt) &&
    !graphPlanarDecision (level12.getD 188 dflt)) = true := by
  decide +kernel

theorem props12_189 : (graphEndpointDecision (level12.getD 189 dflt) && connCheck (level12.getD 189 dflt) &&
    !graphPlanarDecision (level12.getD 189 dflt)) = true := by
  decide +kernel

theorem props12_chunk18 : ∀ i ∈ List.range' 180 10, (graphEndpointDecision (level12.getD i dflt) && connCheck (level12.getD i dflt) &&
    !graphPlanarDecision (level12.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 180 ∨ i = 181 ∨ i = 182 ∨ i = 183 ∨ i = 184 ∨ i = 185 ∨ i = 186 ∨ i = 187 ∨ i = 188 ∨ i = 189 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props12_180, props12_181, props12_182, props12_183, props12_184, props12_185, props12_186, props12_187, props12_188, props12_189]

end SymPlGH.Paper.Census
