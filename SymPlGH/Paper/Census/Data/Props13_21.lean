module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_210 : (graphEndpointDecision (level13.getD 210 dflt) && connCheck (level13.getD 210 dflt) &&
    !graphPlanarDecision (level13.getD 210 dflt)) = true := by
  decide +kernel

theorem props13_211 : (graphEndpointDecision (level13.getD 211 dflt) && connCheck (level13.getD 211 dflt) &&
    !graphPlanarDecision (level13.getD 211 dflt)) = true := by
  decide +kernel

theorem props13_212 : (graphEndpointDecision (level13.getD 212 dflt) && connCheck (level13.getD 212 dflt) &&
    !graphPlanarDecision (level13.getD 212 dflt)) = true := by
  decide +kernel

theorem props13_213 : (graphEndpointDecision (level13.getD 213 dflt) && connCheck (level13.getD 213 dflt) &&
    !graphPlanarDecision (level13.getD 213 dflt)) = true := by
  decide +kernel

theorem props13_214 : (graphEndpointDecision (level13.getD 214 dflt) && connCheck (level13.getD 214 dflt) &&
    !graphPlanarDecision (level13.getD 214 dflt)) = true := by
  decide +kernel

theorem props13_215 : (graphEndpointDecision (level13.getD 215 dflt) && connCheck (level13.getD 215 dflt) &&
    !graphPlanarDecision (level13.getD 215 dflt)) = true := by
  decide +kernel

theorem props13_216 : (graphEndpointDecision (level13.getD 216 dflt) && connCheck (level13.getD 216 dflt) &&
    !graphPlanarDecision (level13.getD 216 dflt)) = true := by
  decide +kernel

theorem props13_217 : (graphEndpointDecision (level13.getD 217 dflt) && connCheck (level13.getD 217 dflt) &&
    !graphPlanarDecision (level13.getD 217 dflt)) = true := by
  decide +kernel

theorem props13_218 : (graphEndpointDecision (level13.getD 218 dflt) && connCheck (level13.getD 218 dflt) &&
    !graphPlanarDecision (level13.getD 218 dflt)) = true := by
  decide +kernel

theorem props13_219 : (graphEndpointDecision (level13.getD 219 dflt) && connCheck (level13.getD 219 dflt) &&
    !graphPlanarDecision (level13.getD 219 dflt)) = true := by
  decide +kernel

theorem props13_chunk21 : ∀ i ∈ List.range' 210 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 210 ∨ i = 211 ∨ i = 212 ∨ i = 213 ∨ i = 214 ∨ i = 215 ∨ i = 216 ∨ i = 217 ∨ i = 218 ∨ i = 219 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_210, props13_211, props13_212, props13_213, props13_214, props13_215, props13_216, props13_217, props13_218, props13_219]

end SymPlGH.Paper.Census
