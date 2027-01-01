module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_240 : (graphEndpointDecision (level13.getD 240 dflt) && connCheck (level13.getD 240 dflt) &&
    !graphPlanarDecision (level13.getD 240 dflt)) = true := by
  decide +kernel

theorem props13_241 : (graphEndpointDecision (level13.getD 241 dflt) && connCheck (level13.getD 241 dflt) &&
    !graphPlanarDecision (level13.getD 241 dflt)) = true := by
  decide +kernel

theorem props13_242 : (graphEndpointDecision (level13.getD 242 dflt) && connCheck (level13.getD 242 dflt) &&
    !graphPlanarDecision (level13.getD 242 dflt)) = true := by
  decide +kernel

theorem props13_243 : (graphEndpointDecision (level13.getD 243 dflt) && connCheck (level13.getD 243 dflt) &&
    !graphPlanarDecision (level13.getD 243 dflt)) = true := by
  decide +kernel

theorem props13_244 : (graphEndpointDecision (level13.getD 244 dflt) && connCheck (level13.getD 244 dflt) &&
    !graphPlanarDecision (level13.getD 244 dflt)) = true := by
  decide +kernel

theorem props13_245 : (graphEndpointDecision (level13.getD 245 dflt) && connCheck (level13.getD 245 dflt) &&
    !graphPlanarDecision (level13.getD 245 dflt)) = true := by
  decide +kernel

theorem props13_246 : (graphEndpointDecision (level13.getD 246 dflt) && connCheck (level13.getD 246 dflt) &&
    !graphPlanarDecision (level13.getD 246 dflt)) = true := by
  decide +kernel

theorem props13_247 : (graphEndpointDecision (level13.getD 247 dflt) && connCheck (level13.getD 247 dflt) &&
    !graphPlanarDecision (level13.getD 247 dflt)) = true := by
  decide +kernel

theorem props13_248 : (graphEndpointDecision (level13.getD 248 dflt) && connCheck (level13.getD 248 dflt) &&
    !graphPlanarDecision (level13.getD 248 dflt)) = true := by
  decide +kernel

theorem props13_249 : (graphEndpointDecision (level13.getD 249 dflt) && connCheck (level13.getD 249 dflt) &&
    !graphPlanarDecision (level13.getD 249 dflt)) = true := by
  decide +kernel

theorem props13_chunk24 : ∀ i ∈ List.range' 240 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 240 ∨ i = 241 ∨ i = 242 ∨ i = 243 ∨ i = 244 ∨ i = 245 ∨ i = 246 ∨ i = 247 ∨ i = 248 ∨ i = 249 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_240, props13_241, props13_242, props13_243, props13_244, props13_245, props13_246, props13_247, props13_248, props13_249]

end SymPlGH.Paper.Census
