module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_4160 : (graphEndpointDecision (level13.getD 4160 dflt) && connCheck (level13.getD 4160 dflt) &&
    !graphPlanarDecision (level13.getD 4160 dflt)) = true := by
  decide +kernel

theorem props13_4161 : (graphEndpointDecision (level13.getD 4161 dflt) && connCheck (level13.getD 4161 dflt) &&
    !graphPlanarDecision (level13.getD 4161 dflt)) = true := by
  decide +kernel

theorem props13_4162 : (graphEndpointDecision (level13.getD 4162 dflt) && connCheck (level13.getD 4162 dflt) &&
    !graphPlanarDecision (level13.getD 4162 dflt)) = true := by
  decide +kernel

theorem props13_4163 : (graphEndpointDecision (level13.getD 4163 dflt) && connCheck (level13.getD 4163 dflt) &&
    !graphPlanarDecision (level13.getD 4163 dflt)) = true := by
  decide +kernel

theorem props13_4164 : (graphEndpointDecision (level13.getD 4164 dflt) && connCheck (level13.getD 4164 dflt) &&
    !graphPlanarDecision (level13.getD 4164 dflt)) = true := by
  decide +kernel

theorem props13_4165 : (graphEndpointDecision (level13.getD 4165 dflt) && connCheck (level13.getD 4165 dflt) &&
    !graphPlanarDecision (level13.getD 4165 dflt)) = true := by
  decide +kernel

theorem props13_4166 : (graphEndpointDecision (level13.getD 4166 dflt) && connCheck (level13.getD 4166 dflt) &&
    !graphPlanarDecision (level13.getD 4166 dflt)) = true := by
  decide +kernel

theorem props13_4167 : (graphEndpointDecision (level13.getD 4167 dflt) && connCheck (level13.getD 4167 dflt) &&
    !graphPlanarDecision (level13.getD 4167 dflt)) = true := by
  decide +kernel

theorem props13_4168 : (graphEndpointDecision (level13.getD 4168 dflt) && connCheck (level13.getD 4168 dflt) &&
    !graphPlanarDecision (level13.getD 4168 dflt)) = true := by
  decide +kernel

theorem props13_4169 : (graphEndpointDecision (level13.getD 4169 dflt) && connCheck (level13.getD 4169 dflt) &&
    !graphPlanarDecision (level13.getD 4169 dflt)) = true := by
  decide +kernel

theorem props13_chunk416 : ∀ i ∈ List.range' 4160 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 4160 ∨ i = 4161 ∨ i = 4162 ∨ i = 4163 ∨ i = 4164 ∨ i = 4165 ∨ i = 4166 ∨ i = 4167 ∨ i = 4168 ∨ i = 4169 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_4160, props13_4161, props13_4162, props13_4163, props13_4164, props13_4165, props13_4166, props13_4167, props13_4168, props13_4169]

end SymPlGH.Paper.Census
