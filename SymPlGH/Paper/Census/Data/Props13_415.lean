module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_4150 : (graphEndpointDecision (level13.getD 4150 dflt) && connCheck (level13.getD 4150 dflt) &&
    !graphPlanarDecision (level13.getD 4150 dflt)) = true := by
  decide +kernel

theorem props13_4151 : (graphEndpointDecision (level13.getD 4151 dflt) && connCheck (level13.getD 4151 dflt) &&
    !graphPlanarDecision (level13.getD 4151 dflt)) = true := by
  decide +kernel

theorem props13_4152 : (graphEndpointDecision (level13.getD 4152 dflt) && connCheck (level13.getD 4152 dflt) &&
    !graphPlanarDecision (level13.getD 4152 dflt)) = true := by
  decide +kernel

theorem props13_4153 : (graphEndpointDecision (level13.getD 4153 dflt) && connCheck (level13.getD 4153 dflt) &&
    !graphPlanarDecision (level13.getD 4153 dflt)) = true := by
  decide +kernel

theorem props13_4154 : (graphEndpointDecision (level13.getD 4154 dflt) && connCheck (level13.getD 4154 dflt) &&
    !graphPlanarDecision (level13.getD 4154 dflt)) = true := by
  decide +kernel

theorem props13_4155 : (graphEndpointDecision (level13.getD 4155 dflt) && connCheck (level13.getD 4155 dflt) &&
    !graphPlanarDecision (level13.getD 4155 dflt)) = true := by
  decide +kernel

theorem props13_4156 : (graphEndpointDecision (level13.getD 4156 dflt) && connCheck (level13.getD 4156 dflt) &&
    !graphPlanarDecision (level13.getD 4156 dflt)) = true := by
  decide +kernel

theorem props13_4157 : (graphEndpointDecision (level13.getD 4157 dflt) && connCheck (level13.getD 4157 dflt) &&
    !graphPlanarDecision (level13.getD 4157 dflt)) = true := by
  decide +kernel

theorem props13_4158 : (graphEndpointDecision (level13.getD 4158 dflt) && connCheck (level13.getD 4158 dflt) &&
    !graphPlanarDecision (level13.getD 4158 dflt)) = true := by
  decide +kernel

theorem props13_4159 : (graphEndpointDecision (level13.getD 4159 dflt) && connCheck (level13.getD 4159 dflt) &&
    !graphPlanarDecision (level13.getD 4159 dflt)) = true := by
  decide +kernel

theorem props13_chunk415 : ∀ i ∈ List.range' 4150 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 4150 ∨ i = 4151 ∨ i = 4152 ∨ i = 4153 ∨ i = 4154 ∨ i = 4155 ∨ i = 4156 ∨ i = 4157 ∨ i = 4158 ∨ i = 4159 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_4150, props13_4151, props13_4152, props13_4153, props13_4154, props13_4155, props13_4156, props13_4157, props13_4158, props13_4159]

end SymPlGH.Paper.Census
