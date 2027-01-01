module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_190 : (graphEndpointDecision (level13.getD 190 dflt) && connCheck (level13.getD 190 dflt) &&
    !graphPlanarDecision (level13.getD 190 dflt)) = true := by
  decide +kernel

theorem props13_191 : (graphEndpointDecision (level13.getD 191 dflt) && connCheck (level13.getD 191 dflt) &&
    !graphPlanarDecision (level13.getD 191 dflt)) = true := by
  decide +kernel

theorem props13_192 : (graphEndpointDecision (level13.getD 192 dflt) && connCheck (level13.getD 192 dflt) &&
    !graphPlanarDecision (level13.getD 192 dflt)) = true := by
  decide +kernel

theorem props13_193 : (graphEndpointDecision (level13.getD 193 dflt) && connCheck (level13.getD 193 dflt) &&
    !graphPlanarDecision (level13.getD 193 dflt)) = true := by
  decide +kernel

theorem props13_194 : (graphEndpointDecision (level13.getD 194 dflt) && connCheck (level13.getD 194 dflt) &&
    !graphPlanarDecision (level13.getD 194 dflt)) = true := by
  decide +kernel

theorem props13_195 : (graphEndpointDecision (level13.getD 195 dflt) && connCheck (level13.getD 195 dflt) &&
    !graphPlanarDecision (level13.getD 195 dflt)) = true := by
  decide +kernel

theorem props13_196 : (graphEndpointDecision (level13.getD 196 dflt) && connCheck (level13.getD 196 dflt) &&
    !graphPlanarDecision (level13.getD 196 dflt)) = true := by
  decide +kernel

theorem props13_197 : (graphEndpointDecision (level13.getD 197 dflt) && connCheck (level13.getD 197 dflt) &&
    !graphPlanarDecision (level13.getD 197 dflt)) = true := by
  decide +kernel

theorem props13_198 : (graphEndpointDecision (level13.getD 198 dflt) && connCheck (level13.getD 198 dflt) &&
    !graphPlanarDecision (level13.getD 198 dflt)) = true := by
  decide +kernel

theorem props13_199 : (graphEndpointDecision (level13.getD 199 dflt) && connCheck (level13.getD 199 dflt) &&
    !graphPlanarDecision (level13.getD 199 dflt)) = true := by
  decide +kernel

theorem props13_chunk19 : ∀ i ∈ List.range' 190 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 190 ∨ i = 191 ∨ i = 192 ∨ i = 193 ∨ i = 194 ∨ i = 195 ∨ i = 196 ∨ i = 197 ∨ i = 198 ∨ i = 199 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_190, props13_191, props13_192, props13_193, props13_194, props13_195, props13_196, props13_197, props13_198, props13_199]

end SymPlGH.Paper.Census
