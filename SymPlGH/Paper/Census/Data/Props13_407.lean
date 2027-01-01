module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_4070 : (graphEndpointDecision (level13.getD 4070 dflt) && connCheck (level13.getD 4070 dflt) &&
    !graphPlanarDecision (level13.getD 4070 dflt)) = true := by
  decide +kernel

theorem props13_4071 : (graphEndpointDecision (level13.getD 4071 dflt) && connCheck (level13.getD 4071 dflt) &&
    !graphPlanarDecision (level13.getD 4071 dflt)) = true := by
  decide +kernel

theorem props13_4072 : (graphEndpointDecision (level13.getD 4072 dflt) && connCheck (level13.getD 4072 dflt) &&
    !graphPlanarDecision (level13.getD 4072 dflt)) = true := by
  decide +kernel

theorem props13_4073 : (graphEndpointDecision (level13.getD 4073 dflt) && connCheck (level13.getD 4073 dflt) &&
    !graphPlanarDecision (level13.getD 4073 dflt)) = true := by
  decide +kernel

theorem props13_4074 : (graphEndpointDecision (level13.getD 4074 dflt) && connCheck (level13.getD 4074 dflt) &&
    !graphPlanarDecision (level13.getD 4074 dflt)) = true := by
  decide +kernel

theorem props13_4075 : (graphEndpointDecision (level13.getD 4075 dflt) && connCheck (level13.getD 4075 dflt) &&
    !graphPlanarDecision (level13.getD 4075 dflt)) = true := by
  decide +kernel

theorem props13_4076 : (graphEndpointDecision (level13.getD 4076 dflt) && connCheck (level13.getD 4076 dflt) &&
    !graphPlanarDecision (level13.getD 4076 dflt)) = true := by
  decide +kernel

theorem props13_4077 : (graphEndpointDecision (level13.getD 4077 dflt) && connCheck (level13.getD 4077 dflt) &&
    !graphPlanarDecision (level13.getD 4077 dflt)) = true := by
  decide +kernel

theorem props13_4078 : (graphEndpointDecision (level13.getD 4078 dflt) && connCheck (level13.getD 4078 dflt) &&
    !graphPlanarDecision (level13.getD 4078 dflt)) = true := by
  decide +kernel

theorem props13_4079 : (graphEndpointDecision (level13.getD 4079 dflt) && connCheck (level13.getD 4079 dflt) &&
    !graphPlanarDecision (level13.getD 4079 dflt)) = true := by
  decide +kernel

theorem props13_chunk407 : ∀ i ∈ List.range' 4070 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 4070 ∨ i = 4071 ∨ i = 4072 ∨ i = 4073 ∨ i = 4074 ∨ i = 4075 ∨ i = 4076 ∨ i = 4077 ∨ i = 4078 ∨ i = 4079 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_4070, props13_4071, props13_4072, props13_4073, props13_4074, props13_4075, props13_4076, props13_4077, props13_4078, props13_4079]

end SymPlGH.Paper.Census
