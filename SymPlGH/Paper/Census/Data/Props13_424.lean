module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_4240 : (graphEndpointDecision (level13.getD 4240 dflt) && connCheck (level13.getD 4240 dflt) &&
    !graphPlanarDecision (level13.getD 4240 dflt)) = true := by
  decide +kernel

theorem props13_4241 : (graphEndpointDecision (level13.getD 4241 dflt) && connCheck (level13.getD 4241 dflt) &&
    !graphPlanarDecision (level13.getD 4241 dflt)) = true := by
  decide +kernel

theorem props13_4242 : (graphEndpointDecision (level13.getD 4242 dflt) && connCheck (level13.getD 4242 dflt) &&
    !graphPlanarDecision (level13.getD 4242 dflt)) = true := by
  decide +kernel

theorem props13_4243 : (graphEndpointDecision (level13.getD 4243 dflt) && connCheck (level13.getD 4243 dflt) &&
    !graphPlanarDecision (level13.getD 4243 dflt)) = true := by
  decide +kernel

theorem props13_4244 : (graphEndpointDecision (level13.getD 4244 dflt) && connCheck (level13.getD 4244 dflt) &&
    !graphPlanarDecision (level13.getD 4244 dflt)) = true := by
  decide +kernel

theorem props13_4245 : (graphEndpointDecision (level13.getD 4245 dflt) && connCheck (level13.getD 4245 dflt) &&
    !graphPlanarDecision (level13.getD 4245 dflt)) = true := by
  decide +kernel

theorem props13_4246 : (graphEndpointDecision (level13.getD 4246 dflt) && connCheck (level13.getD 4246 dflt) &&
    !graphPlanarDecision (level13.getD 4246 dflt)) = true := by
  decide +kernel

theorem props13_4247 : (graphEndpointDecision (level13.getD 4247 dflt) && connCheck (level13.getD 4247 dflt) &&
    !graphPlanarDecision (level13.getD 4247 dflt)) = true := by
  decide +kernel

theorem props13_4248 : (graphEndpointDecision (level13.getD 4248 dflt) && connCheck (level13.getD 4248 dflt) &&
    !graphPlanarDecision (level13.getD 4248 dflt)) = true := by
  decide +kernel

theorem props13_4249 : (graphEndpointDecision (level13.getD 4249 dflt) && connCheck (level13.getD 4249 dflt) &&
    !graphPlanarDecision (level13.getD 4249 dflt)) = true := by
  decide +kernel

theorem props13_chunk424 : ∀ i ∈ List.range' 4240 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 4240 ∨ i = 4241 ∨ i = 4242 ∨ i = 4243 ∨ i = 4244 ∨ i = 4245 ∨ i = 4246 ∨ i = 4247 ∨ i = 4248 ∨ i = 4249 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_4240, props13_4241, props13_4242, props13_4243, props13_4244, props13_4245, props13_4246, props13_4247, props13_4248, props13_4249]

end SymPlGH.Paper.Census
