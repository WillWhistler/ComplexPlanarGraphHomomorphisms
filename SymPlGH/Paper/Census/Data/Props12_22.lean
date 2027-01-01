module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props12_220 : (graphEndpointDecision (level12.getD 220 dflt) && connCheck (level12.getD 220 dflt) &&
    !graphPlanarDecision (level12.getD 220 dflt)) = true := by
  decide +kernel

theorem props12_221 : (graphEndpointDecision (level12.getD 221 dflt) && connCheck (level12.getD 221 dflt) &&
    !graphPlanarDecision (level12.getD 221 dflt)) = true := by
  decide +kernel

theorem props12_222 : (graphEndpointDecision (level12.getD 222 dflt) && connCheck (level12.getD 222 dflt) &&
    !graphPlanarDecision (level12.getD 222 dflt)) = true := by
  decide +kernel

theorem props12_223 : (graphEndpointDecision (level12.getD 223 dflt) && connCheck (level12.getD 223 dflt) &&
    !graphPlanarDecision (level12.getD 223 dflt)) = true := by
  decide +kernel

theorem props12_224 : (graphEndpointDecision (level12.getD 224 dflt) && connCheck (level12.getD 224 dflt) &&
    !graphPlanarDecision (level12.getD 224 dflt)) = true := by
  decide +kernel

theorem props12_225 : (graphEndpointDecision (level12.getD 225 dflt) && connCheck (level12.getD 225 dflt) &&
    !graphPlanarDecision (level12.getD 225 dflt)) = true := by
  decide +kernel

theorem props12_226 : (graphEndpointDecision (level12.getD 226 dflt) && connCheck (level12.getD 226 dflt) &&
    !graphPlanarDecision (level12.getD 226 dflt)) = true := by
  decide +kernel

theorem props12_227 : (graphEndpointDecision (level12.getD 227 dflt) && connCheck (level12.getD 227 dflt) &&
    !graphPlanarDecision (level12.getD 227 dflt)) = true := by
  decide +kernel

theorem props12_228 : (graphEndpointDecision (level12.getD 228 dflt) && connCheck (level12.getD 228 dflt) &&
    !graphPlanarDecision (level12.getD 228 dflt)) = true := by
  decide +kernel

theorem props12_229 : (graphEndpointDecision (level12.getD 229 dflt) && connCheck (level12.getD 229 dflt) &&
    !graphPlanarDecision (level12.getD 229 dflt)) = true := by
  decide +kernel

theorem props12_chunk22 : ∀ i ∈ List.range' 220 10, (graphEndpointDecision (level12.getD i dflt) && connCheck (level12.getD i dflt) &&
    !graphPlanarDecision (level12.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 220 ∨ i = 221 ∨ i = 222 ∨ i = 223 ∨ i = 224 ∨ i = 225 ∨ i = 226 ∨ i = 227 ∨ i = 228 ∨ i = 229 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props12_220, props12_221, props12_222, props12_223, props12_224, props12_225, props12_226, props12_227, props12_228, props12_229]

end SymPlGH.Paper.Census
