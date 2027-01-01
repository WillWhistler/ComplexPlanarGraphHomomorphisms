module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_4170 : (graphEndpointDecision (level13.getD 4170 dflt) && connCheck (level13.getD 4170 dflt) &&
    !graphPlanarDecision (level13.getD 4170 dflt)) = true := by
  decide +kernel

theorem props13_4171 : (graphEndpointDecision (level13.getD 4171 dflt) && connCheck (level13.getD 4171 dflt) &&
    !graphPlanarDecision (level13.getD 4171 dflt)) = true := by
  decide +kernel

theorem props13_4172 : (graphEndpointDecision (level13.getD 4172 dflt) && connCheck (level13.getD 4172 dflt) &&
    !graphPlanarDecision (level13.getD 4172 dflt)) = true := by
  decide +kernel

theorem props13_4173 : (graphEndpointDecision (level13.getD 4173 dflt) && connCheck (level13.getD 4173 dflt) &&
    !graphPlanarDecision (level13.getD 4173 dflt)) = true := by
  decide +kernel

theorem props13_4174 : (graphEndpointDecision (level13.getD 4174 dflt) && connCheck (level13.getD 4174 dflt) &&
    !graphPlanarDecision (level13.getD 4174 dflt)) = true := by
  decide +kernel

theorem props13_4175 : (graphEndpointDecision (level13.getD 4175 dflt) && connCheck (level13.getD 4175 dflt) &&
    !graphPlanarDecision (level13.getD 4175 dflt)) = true := by
  decide +kernel

theorem props13_4176 : (graphEndpointDecision (level13.getD 4176 dflt) && connCheck (level13.getD 4176 dflt) &&
    !graphPlanarDecision (level13.getD 4176 dflt)) = true := by
  decide +kernel

theorem props13_4177 : (graphEndpointDecision (level13.getD 4177 dflt) && connCheck (level13.getD 4177 dflt) &&
    !graphPlanarDecision (level13.getD 4177 dflt)) = true := by
  decide +kernel

theorem props13_4178 : (graphEndpointDecision (level13.getD 4178 dflt) && connCheck (level13.getD 4178 dflt) &&
    !graphPlanarDecision (level13.getD 4178 dflt)) = true := by
  decide +kernel

theorem props13_4179 : (graphEndpointDecision (level13.getD 4179 dflt) && connCheck (level13.getD 4179 dflt) &&
    !graphPlanarDecision (level13.getD 4179 dflt)) = true := by
  decide +kernel

theorem props13_chunk417 : ∀ i ∈ List.range' 4170 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 4170 ∨ i = 4171 ∨ i = 4172 ∨ i = 4173 ∨ i = 4174 ∨ i = 4175 ∨ i = 4176 ∨ i = 4177 ∨ i = 4178 ∨ i = 4179 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_4170, props13_4171, props13_4172, props13_4173, props13_4174, props13_4175, props13_4176, props13_4177, props13_4178, props13_4179]

end SymPlGH.Paper.Census
