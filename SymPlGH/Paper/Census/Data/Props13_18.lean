module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_180 : (graphEndpointDecision (level13.getD 180 dflt) && connCheck (level13.getD 180 dflt) &&
    !graphPlanarDecision (level13.getD 180 dflt)) = true := by
  decide +kernel

theorem props13_181 : (graphEndpointDecision (level13.getD 181 dflt) && connCheck (level13.getD 181 dflt) &&
    !graphPlanarDecision (level13.getD 181 dflt)) = true := by
  decide +kernel

theorem props13_182 : (graphEndpointDecision (level13.getD 182 dflt) && connCheck (level13.getD 182 dflt) &&
    !graphPlanarDecision (level13.getD 182 dflt)) = true := by
  decide +kernel

theorem props13_183 : (graphEndpointDecision (level13.getD 183 dflt) && connCheck (level13.getD 183 dflt) &&
    !graphPlanarDecision (level13.getD 183 dflt)) = true := by
  decide +kernel

theorem props13_184 : (graphEndpointDecision (level13.getD 184 dflt) && connCheck (level13.getD 184 dflt) &&
    !graphPlanarDecision (level13.getD 184 dflt)) = true := by
  decide +kernel

theorem props13_185 : (graphEndpointDecision (level13.getD 185 dflt) && connCheck (level13.getD 185 dflt) &&
    !graphPlanarDecision (level13.getD 185 dflt)) = true := by
  decide +kernel

theorem props13_186 : (graphEndpointDecision (level13.getD 186 dflt) && connCheck (level13.getD 186 dflt) &&
    !graphPlanarDecision (level13.getD 186 dflt)) = true := by
  decide +kernel

theorem props13_187 : (graphEndpointDecision (level13.getD 187 dflt) && connCheck (level13.getD 187 dflt) &&
    !graphPlanarDecision (level13.getD 187 dflt)) = true := by
  decide +kernel

theorem props13_188 : (graphEndpointDecision (level13.getD 188 dflt) && connCheck (level13.getD 188 dflt) &&
    !graphPlanarDecision (level13.getD 188 dflt)) = true := by
  decide +kernel

theorem props13_189 : (graphEndpointDecision (level13.getD 189 dflt) && connCheck (level13.getD 189 dflt) &&
    !graphPlanarDecision (level13.getD 189 dflt)) = true := by
  decide +kernel

theorem props13_chunk18 : ∀ i ∈ List.range' 180 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 180 ∨ i = 181 ∨ i = 182 ∨ i = 183 ∨ i = 184 ∨ i = 185 ∨ i = 186 ∨ i = 187 ∨ i = 188 ∨ i = 189 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_180, props13_181, props13_182, props13_183, props13_184, props13_185, props13_186, props13_187, props13_188, props13_189]

end SymPlGH.Paper.Census
