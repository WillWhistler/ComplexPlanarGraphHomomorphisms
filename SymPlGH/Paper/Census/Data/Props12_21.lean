module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props12_210 : (graphEndpointDecision (level12.getD 210 dflt) && connCheck (level12.getD 210 dflt) &&
    !graphPlanarDecision (level12.getD 210 dflt)) = true := by
  decide +kernel

theorem props12_211 : (graphEndpointDecision (level12.getD 211 dflt) && connCheck (level12.getD 211 dflt) &&
    !graphPlanarDecision (level12.getD 211 dflt)) = true := by
  decide +kernel

theorem props12_212 : (graphEndpointDecision (level12.getD 212 dflt) && connCheck (level12.getD 212 dflt) &&
    !graphPlanarDecision (level12.getD 212 dflt)) = true := by
  decide +kernel

theorem props12_213 : (graphEndpointDecision (level12.getD 213 dflt) && connCheck (level12.getD 213 dflt) &&
    !graphPlanarDecision (level12.getD 213 dflt)) = true := by
  decide +kernel

theorem props12_214 : (graphEndpointDecision (level12.getD 214 dflt) && connCheck (level12.getD 214 dflt) &&
    !graphPlanarDecision (level12.getD 214 dflt)) = true := by
  decide +kernel

theorem props12_215 : (graphEndpointDecision (level12.getD 215 dflt) && connCheck (level12.getD 215 dflt) &&
    !graphPlanarDecision (level12.getD 215 dflt)) = true := by
  decide +kernel

theorem props12_216 : (graphEndpointDecision (level12.getD 216 dflt) && connCheck (level12.getD 216 dflt) &&
    !graphPlanarDecision (level12.getD 216 dflt)) = true := by
  decide +kernel

theorem props12_217 : (graphEndpointDecision (level12.getD 217 dflt) && connCheck (level12.getD 217 dflt) &&
    !graphPlanarDecision (level12.getD 217 dflt)) = true := by
  decide +kernel

theorem props12_218 : (graphEndpointDecision (level12.getD 218 dflt) && connCheck (level12.getD 218 dflt) &&
    !graphPlanarDecision (level12.getD 218 dflt)) = true := by
  decide +kernel

theorem props12_219 : (graphEndpointDecision (level12.getD 219 dflt) && connCheck (level12.getD 219 dflt) &&
    !graphPlanarDecision (level12.getD 219 dflt)) = true := by
  decide +kernel

theorem props12_chunk21 : ∀ i ∈ List.range' 210 10, (graphEndpointDecision (level12.getD i dflt) && connCheck (level12.getD i dflt) &&
    !graphPlanarDecision (level12.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 210 ∨ i = 211 ∨ i = 212 ∨ i = 213 ∨ i = 214 ∨ i = 215 ∨ i = 216 ∨ i = 217 ∨ i = 218 ∨ i = 219 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props12_210, props12_211, props12_212, props12_213, props12_214, props12_215, props12_216, props12_217, props12_218, props12_219]

end SymPlGH.Paper.Census
