module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_4180 : (graphEndpointDecision (level13.getD 4180 dflt) && connCheck (level13.getD 4180 dflt) &&
    !graphPlanarDecision (level13.getD 4180 dflt)) = true := by
  decide +kernel

theorem props13_4181 : (graphEndpointDecision (level13.getD 4181 dflt) && connCheck (level13.getD 4181 dflt) &&
    !graphPlanarDecision (level13.getD 4181 dflt)) = true := by
  decide +kernel

theorem props13_4182 : (graphEndpointDecision (level13.getD 4182 dflt) && connCheck (level13.getD 4182 dflt) &&
    !graphPlanarDecision (level13.getD 4182 dflt)) = true := by
  decide +kernel

theorem props13_4183 : (graphEndpointDecision (level13.getD 4183 dflt) && connCheck (level13.getD 4183 dflt) &&
    !graphPlanarDecision (level13.getD 4183 dflt)) = true := by
  decide +kernel

theorem props13_4184 : (graphEndpointDecision (level13.getD 4184 dflt) && connCheck (level13.getD 4184 dflt) &&
    !graphPlanarDecision (level13.getD 4184 dflt)) = true := by
  decide +kernel

theorem props13_4185 : (graphEndpointDecision (level13.getD 4185 dflt) && connCheck (level13.getD 4185 dflt) &&
    !graphPlanarDecision (level13.getD 4185 dflt)) = true := by
  decide +kernel

theorem props13_4186 : (graphEndpointDecision (level13.getD 4186 dflt) && connCheck (level13.getD 4186 dflt) &&
    !graphPlanarDecision (level13.getD 4186 dflt)) = true := by
  decide +kernel

theorem props13_4187 : (graphEndpointDecision (level13.getD 4187 dflt) && connCheck (level13.getD 4187 dflt) &&
    !graphPlanarDecision (level13.getD 4187 dflt)) = true := by
  decide +kernel

theorem props13_4188 : (graphEndpointDecision (level13.getD 4188 dflt) && connCheck (level13.getD 4188 dflt) &&
    !graphPlanarDecision (level13.getD 4188 dflt)) = true := by
  decide +kernel

theorem props13_4189 : (graphEndpointDecision (level13.getD 4189 dflt) && connCheck (level13.getD 4189 dflt) &&
    !graphPlanarDecision (level13.getD 4189 dflt)) = true := by
  decide +kernel

theorem props13_chunk418 : ∀ i ∈ List.range' 4180 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 4180 ∨ i = 4181 ∨ i = 4182 ∨ i = 4183 ∨ i = 4184 ∨ i = 4185 ∨ i = 4186 ∨ i = 4187 ∨ i = 4188 ∨ i = 4189 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_4180, props13_4181, props13_4182, props13_4183, props13_4184, props13_4185, props13_4186, props13_4187, props13_4188, props13_4189]

end SymPlGH.Paper.Census
