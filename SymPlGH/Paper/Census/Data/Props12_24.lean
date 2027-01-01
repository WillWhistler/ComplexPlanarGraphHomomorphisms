module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props12_240 : (graphEndpointDecision (level12.getD 240 dflt) && connCheck (level12.getD 240 dflt) &&
    !graphPlanarDecision (level12.getD 240 dflt)) = true := by
  decide +kernel

theorem props12_241 : (graphEndpointDecision (level12.getD 241 dflt) && connCheck (level12.getD 241 dflt) &&
    !graphPlanarDecision (level12.getD 241 dflt)) = true := by
  decide +kernel

theorem props12_242 : (graphEndpointDecision (level12.getD 242 dflt) && connCheck (level12.getD 242 dflt) &&
    !graphPlanarDecision (level12.getD 242 dflt)) = true := by
  decide +kernel

theorem props12_243 : (graphEndpointDecision (level12.getD 243 dflt) && connCheck (level12.getD 243 dflt) &&
    !graphPlanarDecision (level12.getD 243 dflt)) = true := by
  decide +kernel

theorem props12_244 : (graphEndpointDecision (level12.getD 244 dflt) && connCheck (level12.getD 244 dflt) &&
    !graphPlanarDecision (level12.getD 244 dflt)) = true := by
  decide +kernel

theorem props12_245 : (graphEndpointDecision (level12.getD 245 dflt) && connCheck (level12.getD 245 dflt) &&
    !graphPlanarDecision (level12.getD 245 dflt)) = true := by
  decide +kernel

theorem props12_246 : (graphEndpointDecision (level12.getD 246 dflt) && connCheck (level12.getD 246 dflt) &&
    !graphPlanarDecision (level12.getD 246 dflt)) = true := by
  decide +kernel

theorem props12_247 : (graphEndpointDecision (level12.getD 247 dflt) && connCheck (level12.getD 247 dflt) &&
    !graphPlanarDecision (level12.getD 247 dflt)) = true := by
  decide +kernel

theorem props12_248 : (graphEndpointDecision (level12.getD 248 dflt) && connCheck (level12.getD 248 dflt) &&
    !graphPlanarDecision (level12.getD 248 dflt)) = true := by
  decide +kernel

theorem props12_249 : (graphEndpointDecision (level12.getD 249 dflt) && connCheck (level12.getD 249 dflt) &&
    !graphPlanarDecision (level12.getD 249 dflt)) = true := by
  decide +kernel

theorem props12_chunk24 : ∀ i ∈ List.range' 240 10, (graphEndpointDecision (level12.getD i dflt) && connCheck (level12.getD i dflt) &&
    !graphPlanarDecision (level12.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 240 ∨ i = 241 ∨ i = 242 ∨ i = 243 ∨ i = 244 ∨ i = 245 ∨ i = 246 ∨ i = 247 ∨ i = 248 ∨ i = 249 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props12_240, props12_241, props12_242, props12_243, props12_244, props12_245, props12_246, props12_247, props12_248, props12_249]

end SymPlGH.Paper.Census
