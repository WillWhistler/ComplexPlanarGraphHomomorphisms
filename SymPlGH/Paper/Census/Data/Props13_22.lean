module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_220 : (graphEndpointDecision (level13.getD 220 dflt) && connCheck (level13.getD 220 dflt) &&
    !graphPlanarDecision (level13.getD 220 dflt)) = true := by
  decide +kernel

theorem props13_221 : (graphEndpointDecision (level13.getD 221 dflt) && connCheck (level13.getD 221 dflt) &&
    !graphPlanarDecision (level13.getD 221 dflt)) = true := by
  decide +kernel

theorem props13_222 : (graphEndpointDecision (level13.getD 222 dflt) && connCheck (level13.getD 222 dflt) &&
    !graphPlanarDecision (level13.getD 222 dflt)) = true := by
  decide +kernel

theorem props13_223 : (graphEndpointDecision (level13.getD 223 dflt) && connCheck (level13.getD 223 dflt) &&
    !graphPlanarDecision (level13.getD 223 dflt)) = true := by
  decide +kernel

theorem props13_224 : (graphEndpointDecision (level13.getD 224 dflt) && connCheck (level13.getD 224 dflt) &&
    !graphPlanarDecision (level13.getD 224 dflt)) = true := by
  decide +kernel

theorem props13_225 : (graphEndpointDecision (level13.getD 225 dflt) && connCheck (level13.getD 225 dflt) &&
    !graphPlanarDecision (level13.getD 225 dflt)) = true := by
  decide +kernel

theorem props13_226 : (graphEndpointDecision (level13.getD 226 dflt) && connCheck (level13.getD 226 dflt) &&
    !graphPlanarDecision (level13.getD 226 dflt)) = true := by
  decide +kernel

theorem props13_227 : (graphEndpointDecision (level13.getD 227 dflt) && connCheck (level13.getD 227 dflt) &&
    !graphPlanarDecision (level13.getD 227 dflt)) = true := by
  decide +kernel

theorem props13_228 : (graphEndpointDecision (level13.getD 228 dflt) && connCheck (level13.getD 228 dflt) &&
    !graphPlanarDecision (level13.getD 228 dflt)) = true := by
  decide +kernel

theorem props13_229 : (graphEndpointDecision (level13.getD 229 dflt) && connCheck (level13.getD 229 dflt) &&
    !graphPlanarDecision (level13.getD 229 dflt)) = true := by
  decide +kernel

theorem props13_chunk22 : ∀ i ∈ List.range' 220 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 220 ∨ i = 221 ∨ i = 222 ∨ i = 223 ∨ i = 224 ∨ i = 225 ∨ i = 226 ∨ i = 227 ∨ i = 228 ∨ i = 229 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_220, props13_221, props13_222, props13_223, props13_224, props13_225, props13_226, props13_227, props13_228, props13_229]

end SymPlGH.Paper.Census
