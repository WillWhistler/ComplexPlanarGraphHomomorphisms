module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props12_190 : (graphEndpointDecision (level12.getD 190 dflt) && connCheck (level12.getD 190 dflt) &&
    !graphPlanarDecision (level12.getD 190 dflt)) = true := by
  decide +kernel

theorem props12_191 : (graphEndpointDecision (level12.getD 191 dflt) && connCheck (level12.getD 191 dflt) &&
    !graphPlanarDecision (level12.getD 191 dflt)) = true := by
  decide +kernel

theorem props12_192 : (graphEndpointDecision (level12.getD 192 dflt) && connCheck (level12.getD 192 dflt) &&
    !graphPlanarDecision (level12.getD 192 dflt)) = true := by
  decide +kernel

theorem props12_193 : (graphEndpointDecision (level12.getD 193 dflt) && connCheck (level12.getD 193 dflt) &&
    !graphPlanarDecision (level12.getD 193 dflt)) = true := by
  decide +kernel

theorem props12_194 : (graphEndpointDecision (level12.getD 194 dflt) && connCheck (level12.getD 194 dflt) &&
    !graphPlanarDecision (level12.getD 194 dflt)) = true := by
  decide +kernel

theorem props12_195 : (graphEndpointDecision (level12.getD 195 dflt) && connCheck (level12.getD 195 dflt) &&
    !graphPlanarDecision (level12.getD 195 dflt)) = true := by
  decide +kernel

theorem props12_196 : (graphEndpointDecision (level12.getD 196 dflt) && connCheck (level12.getD 196 dflt) &&
    !graphPlanarDecision (level12.getD 196 dflt)) = true := by
  decide +kernel

theorem props12_197 : (graphEndpointDecision (level12.getD 197 dflt) && connCheck (level12.getD 197 dflt) &&
    !graphPlanarDecision (level12.getD 197 dflt)) = true := by
  decide +kernel

theorem props12_198 : (graphEndpointDecision (level12.getD 198 dflt) && connCheck (level12.getD 198 dflt) &&
    !graphPlanarDecision (level12.getD 198 dflt)) = true := by
  decide +kernel

theorem props12_199 : (graphEndpointDecision (level12.getD 199 dflt) && connCheck (level12.getD 199 dflt) &&
    !graphPlanarDecision (level12.getD 199 dflt)) = true := by
  decide +kernel

theorem props12_chunk19 : ∀ i ∈ List.range' 190 10, (graphEndpointDecision (level12.getD i dflt) && connCheck (level12.getD i dflt) &&
    !graphPlanarDecision (level12.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 190 ∨ i = 191 ∨ i = 192 ∨ i = 193 ∨ i = 194 ∨ i = 195 ∨ i = 196 ∨ i = 197 ∨ i = 198 ∨ i = 199 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props12_190, props12_191, props12_192, props12_193, props12_194, props12_195, props12_196, props12_197, props12_198, props12_199]

end SymPlGH.Paper.Census
