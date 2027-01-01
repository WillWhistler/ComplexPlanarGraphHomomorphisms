module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_4080 : (graphEndpointDecision (level13.getD 4080 dflt) && connCheck (level13.getD 4080 dflt) &&
    !graphPlanarDecision (level13.getD 4080 dflt)) = true := by
  decide +kernel

theorem props13_4081 : (graphEndpointDecision (level13.getD 4081 dflt) && connCheck (level13.getD 4081 dflt) &&
    !graphPlanarDecision (level13.getD 4081 dflt)) = true := by
  decide +kernel

theorem props13_4082 : (graphEndpointDecision (level13.getD 4082 dflt) && connCheck (level13.getD 4082 dflt) &&
    !graphPlanarDecision (level13.getD 4082 dflt)) = true := by
  decide +kernel

theorem props13_4083 : (graphEndpointDecision (level13.getD 4083 dflt) && connCheck (level13.getD 4083 dflt) &&
    !graphPlanarDecision (level13.getD 4083 dflt)) = true := by
  decide +kernel

theorem props13_4084 : (graphEndpointDecision (level13.getD 4084 dflt) && connCheck (level13.getD 4084 dflt) &&
    !graphPlanarDecision (level13.getD 4084 dflt)) = true := by
  decide +kernel

theorem props13_4085 : (graphEndpointDecision (level13.getD 4085 dflt) && connCheck (level13.getD 4085 dflt) &&
    !graphPlanarDecision (level13.getD 4085 dflt)) = true := by
  decide +kernel

theorem props13_4086 : (graphEndpointDecision (level13.getD 4086 dflt) && connCheck (level13.getD 4086 dflt) &&
    !graphPlanarDecision (level13.getD 4086 dflt)) = true := by
  decide +kernel

theorem props13_4087 : (graphEndpointDecision (level13.getD 4087 dflt) && connCheck (level13.getD 4087 dflt) &&
    !graphPlanarDecision (level13.getD 4087 dflt)) = true := by
  decide +kernel

theorem props13_4088 : (graphEndpointDecision (level13.getD 4088 dflt) && connCheck (level13.getD 4088 dflt) &&
    !graphPlanarDecision (level13.getD 4088 dflt)) = true := by
  decide +kernel

theorem props13_4089 : (graphEndpointDecision (level13.getD 4089 dflt) && connCheck (level13.getD 4089 dflt) &&
    !graphPlanarDecision (level13.getD 4089 dflt)) = true := by
  decide +kernel

theorem props13_chunk408 : ∀ i ∈ List.range' 4080 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 4080 ∨ i = 4081 ∨ i = 4082 ∨ i = 4083 ∨ i = 4084 ∨ i = 4085 ∨ i = 4086 ∨ i = 4087 ∨ i = 4088 ∨ i = 4089 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_4080, props13_4081, props13_4082, props13_4083, props13_4084, props13_4085, props13_4086, props13_4087, props13_4088, props13_4089]

end SymPlGH.Paper.Census
