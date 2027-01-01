module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_170 : (graphEndpointDecision (level13.getD 170 dflt) && connCheck (level13.getD 170 dflt) &&
    !graphPlanarDecision (level13.getD 170 dflt)) = true := by
  decide +kernel

theorem props13_171 : (graphEndpointDecision (level13.getD 171 dflt) && connCheck (level13.getD 171 dflt) &&
    !graphPlanarDecision (level13.getD 171 dflt)) = true := by
  decide +kernel

theorem props13_172 : (graphEndpointDecision (level13.getD 172 dflt) && connCheck (level13.getD 172 dflt) &&
    !graphPlanarDecision (level13.getD 172 dflt)) = true := by
  decide +kernel

theorem props13_173 : (graphEndpointDecision (level13.getD 173 dflt) && connCheck (level13.getD 173 dflt) &&
    !graphPlanarDecision (level13.getD 173 dflt)) = true := by
  decide +kernel

theorem props13_174 : (graphEndpointDecision (level13.getD 174 dflt) && connCheck (level13.getD 174 dflt) &&
    !graphPlanarDecision (level13.getD 174 dflt)) = true := by
  decide +kernel

theorem props13_175 : (graphEndpointDecision (level13.getD 175 dflt) && connCheck (level13.getD 175 dflt) &&
    !graphPlanarDecision (level13.getD 175 dflt)) = true := by
  decide +kernel

theorem props13_176 : (graphEndpointDecision (level13.getD 176 dflt) && connCheck (level13.getD 176 dflt) &&
    !graphPlanarDecision (level13.getD 176 dflt)) = true := by
  decide +kernel

theorem props13_177 : (graphEndpointDecision (level13.getD 177 dflt) && connCheck (level13.getD 177 dflt) &&
    !graphPlanarDecision (level13.getD 177 dflt)) = true := by
  decide +kernel

theorem props13_178 : (graphEndpointDecision (level13.getD 178 dflt) && connCheck (level13.getD 178 dflt) &&
    !graphPlanarDecision (level13.getD 178 dflt)) = true := by
  decide +kernel

theorem props13_179 : (graphEndpointDecision (level13.getD 179 dflt) && connCheck (level13.getD 179 dflt) &&
    !graphPlanarDecision (level13.getD 179 dflt)) = true := by
  decide +kernel

theorem props13_chunk17 : ∀ i ∈ List.range' 170 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 170 ∨ i = 171 ∨ i = 172 ∨ i = 173 ∨ i = 174 ∨ i = 175 ∨ i = 176 ∨ i = 177 ∨ i = 178 ∨ i = 179 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_170, props13_171, props13_172, props13_173, props13_174, props13_175, props13_176, props13_177, props13_178, props13_179]

end SymPlGH.Paper.Census
