module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_4060 : (graphEndpointDecision (level13.getD 4060 dflt) && connCheck (level13.getD 4060 dflt) &&
    !graphPlanarDecision (level13.getD 4060 dflt)) = true := by
  decide +kernel

theorem props13_4061 : (graphEndpointDecision (level13.getD 4061 dflt) && connCheck (level13.getD 4061 dflt) &&
    !graphPlanarDecision (level13.getD 4061 dflt)) = true := by
  decide +kernel

theorem props13_4062 : (graphEndpointDecision (level13.getD 4062 dflt) && connCheck (level13.getD 4062 dflt) &&
    !graphPlanarDecision (level13.getD 4062 dflt)) = true := by
  decide +kernel

theorem props13_4063 : (graphEndpointDecision (level13.getD 4063 dflt) && connCheck (level13.getD 4063 dflt) &&
    !graphPlanarDecision (level13.getD 4063 dflt)) = true := by
  decide +kernel

theorem props13_4064 : (graphEndpointDecision (level13.getD 4064 dflt) && connCheck (level13.getD 4064 dflt) &&
    !graphPlanarDecision (level13.getD 4064 dflt)) = true := by
  decide +kernel

theorem props13_4065 : (graphEndpointDecision (level13.getD 4065 dflt) && connCheck (level13.getD 4065 dflt) &&
    !graphPlanarDecision (level13.getD 4065 dflt)) = true := by
  decide +kernel

theorem props13_4066 : (graphEndpointDecision (level13.getD 4066 dflt) && connCheck (level13.getD 4066 dflt) &&
    !graphPlanarDecision (level13.getD 4066 dflt)) = true := by
  decide +kernel

theorem props13_4067 : (graphEndpointDecision (level13.getD 4067 dflt) && connCheck (level13.getD 4067 dflt) &&
    !graphPlanarDecision (level13.getD 4067 dflt)) = true := by
  decide +kernel

theorem props13_4068 : (graphEndpointDecision (level13.getD 4068 dflt) && connCheck (level13.getD 4068 dflt) &&
    !graphPlanarDecision (level13.getD 4068 dflt)) = true := by
  decide +kernel

theorem props13_4069 : (graphEndpointDecision (level13.getD 4069 dflt) && connCheck (level13.getD 4069 dflt) &&
    !graphPlanarDecision (level13.getD 4069 dflt)) = true := by
  decide +kernel

theorem props13_chunk406 : ∀ i ∈ List.range' 4060 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 4060 ∨ i = 4061 ∨ i = 4062 ∨ i = 4063 ∨ i = 4064 ∨ i = 4065 ∨ i = 4066 ∨ i = 4067 ∨ i = 4068 ∨ i = 4069 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_4060, props13_4061, props13_4062, props13_4063, props13_4064, props13_4065, props13_4066, props13_4067, props13_4068, props13_4069]

end SymPlGH.Paper.Census
