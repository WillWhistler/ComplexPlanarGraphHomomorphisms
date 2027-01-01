module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_4200 : (graphEndpointDecision (level13.getD 4200 dflt) && connCheck (level13.getD 4200 dflt) &&
    !graphPlanarDecision (level13.getD 4200 dflt)) = true := by
  decide +kernel

theorem props13_4201 : (graphEndpointDecision (level13.getD 4201 dflt) && connCheck (level13.getD 4201 dflt) &&
    !graphPlanarDecision (level13.getD 4201 dflt)) = true := by
  decide +kernel

theorem props13_4202 : (graphEndpointDecision (level13.getD 4202 dflt) && connCheck (level13.getD 4202 dflt) &&
    !graphPlanarDecision (level13.getD 4202 dflt)) = true := by
  decide +kernel

theorem props13_4203 : (graphEndpointDecision (level13.getD 4203 dflt) && connCheck (level13.getD 4203 dflt) &&
    !graphPlanarDecision (level13.getD 4203 dflt)) = true := by
  decide +kernel

theorem props13_4204 : (graphEndpointDecision (level13.getD 4204 dflt) && connCheck (level13.getD 4204 dflt) &&
    !graphPlanarDecision (level13.getD 4204 dflt)) = true := by
  decide +kernel

theorem props13_4205 : (graphEndpointDecision (level13.getD 4205 dflt) && connCheck (level13.getD 4205 dflt) &&
    !graphPlanarDecision (level13.getD 4205 dflt)) = true := by
  decide +kernel

theorem props13_4206 : (graphEndpointDecision (level13.getD 4206 dflt) && connCheck (level13.getD 4206 dflt) &&
    !graphPlanarDecision (level13.getD 4206 dflt)) = true := by
  decide +kernel

theorem props13_4207 : (graphEndpointDecision (level13.getD 4207 dflt) && connCheck (level13.getD 4207 dflt) &&
    !graphPlanarDecision (level13.getD 4207 dflt)) = true := by
  decide +kernel

theorem props13_4208 : (graphEndpointDecision (level13.getD 4208 dflt) && connCheck (level13.getD 4208 dflt) &&
    !graphPlanarDecision (level13.getD 4208 dflt)) = true := by
  decide +kernel

theorem props13_4209 : (graphEndpointDecision (level13.getD 4209 dflt) && connCheck (level13.getD 4209 dflt) &&
    !graphPlanarDecision (level13.getD 4209 dflt)) = true := by
  decide +kernel

theorem props13_chunk420 : ∀ i ∈ List.range' 4200 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 4200 ∨ i = 4201 ∨ i = 4202 ∨ i = 4203 ∨ i = 4204 ∨ i = 4205 ∨ i = 4206 ∨ i = 4207 ∨ i = 4208 ∨ i = 4209 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_4200, props13_4201, props13_4202, props13_4203, props13_4204, props13_4205, props13_4206, props13_4207, props13_4208, props13_4209]

end SymPlGH.Paper.Census
