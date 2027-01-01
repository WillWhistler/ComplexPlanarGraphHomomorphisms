module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_4250 : (graphEndpointDecision (level13.getD 4250 dflt) && connCheck (level13.getD 4250 dflt) &&
    !graphPlanarDecision (level13.getD 4250 dflt)) = true := by
  decide +kernel

theorem props13_4251 : (graphEndpointDecision (level13.getD 4251 dflt) && connCheck (level13.getD 4251 dflt) &&
    !graphPlanarDecision (level13.getD 4251 dflt)) = true := by
  decide +kernel

theorem props13_4252 : (graphEndpointDecision (level13.getD 4252 dflt) && connCheck (level13.getD 4252 dflt) &&
    !graphPlanarDecision (level13.getD 4252 dflt)) = true := by
  decide +kernel

theorem props13_4253 : (graphEndpointDecision (level13.getD 4253 dflt) && connCheck (level13.getD 4253 dflt) &&
    !graphPlanarDecision (level13.getD 4253 dflt)) = true := by
  decide +kernel

theorem props13_4254 : (graphEndpointDecision (level13.getD 4254 dflt) && connCheck (level13.getD 4254 dflt) &&
    !graphPlanarDecision (level13.getD 4254 dflt)) = true := by
  decide +kernel

theorem props13_4255 : (graphEndpointDecision (level13.getD 4255 dflt) && connCheck (level13.getD 4255 dflt) &&
    !graphPlanarDecision (level13.getD 4255 dflt)) = true := by
  decide +kernel

theorem props13_4256 : (graphEndpointDecision (level13.getD 4256 dflt) && connCheck (level13.getD 4256 dflt) &&
    !graphPlanarDecision (level13.getD 4256 dflt)) = true := by
  decide +kernel

theorem props13_4257 : (graphEndpointDecision (level13.getD 4257 dflt) && connCheck (level13.getD 4257 dflt) &&
    !graphPlanarDecision (level13.getD 4257 dflt)) = true := by
  decide +kernel

theorem props13_4258 : (graphEndpointDecision (level13.getD 4258 dflt) && connCheck (level13.getD 4258 dflt) &&
    !graphPlanarDecision (level13.getD 4258 dflt)) = true := by
  decide +kernel

theorem props13_4259 : (graphEndpointDecision (level13.getD 4259 dflt) && connCheck (level13.getD 4259 dflt) &&
    !graphPlanarDecision (level13.getD 4259 dflt)) = true := by
  decide +kernel

theorem props13_chunk425 : ∀ i ∈ List.range' 4250 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 4250 ∨ i = 4251 ∨ i = 4252 ∨ i = 4253 ∨ i = 4254 ∨ i = 4255 ∨ i = 4256 ∨ i = 4257 ∨ i = 4258 ∨ i = 4259 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_4250, props13_4251, props13_4252, props13_4253, props13_4254, props13_4255, props13_4256, props13_4257, props13_4258, props13_4259]

end SymPlGH.Paper.Census
