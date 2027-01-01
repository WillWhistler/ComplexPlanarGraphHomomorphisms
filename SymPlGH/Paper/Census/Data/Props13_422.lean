module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_4220 : (graphEndpointDecision (level13.getD 4220 dflt) && connCheck (level13.getD 4220 dflt) &&
    !graphPlanarDecision (level13.getD 4220 dflt)) = true := by
  decide +kernel

theorem props13_4221 : (graphEndpointDecision (level13.getD 4221 dflt) && connCheck (level13.getD 4221 dflt) &&
    !graphPlanarDecision (level13.getD 4221 dflt)) = true := by
  decide +kernel

theorem props13_4222 : (graphEndpointDecision (level13.getD 4222 dflt) && connCheck (level13.getD 4222 dflt) &&
    !graphPlanarDecision (level13.getD 4222 dflt)) = true := by
  decide +kernel

theorem props13_4223 : (graphEndpointDecision (level13.getD 4223 dflt) && connCheck (level13.getD 4223 dflt) &&
    !graphPlanarDecision (level13.getD 4223 dflt)) = true := by
  decide +kernel

theorem props13_4224 : (graphEndpointDecision (level13.getD 4224 dflt) && connCheck (level13.getD 4224 dflt) &&
    !graphPlanarDecision (level13.getD 4224 dflt)) = true := by
  decide +kernel

theorem props13_4225 : (graphEndpointDecision (level13.getD 4225 dflt) && connCheck (level13.getD 4225 dflt) &&
    !graphPlanarDecision (level13.getD 4225 dflt)) = true := by
  decide +kernel

theorem props13_4226 : (graphEndpointDecision (level13.getD 4226 dflt) && connCheck (level13.getD 4226 dflt) &&
    !graphPlanarDecision (level13.getD 4226 dflt)) = true := by
  decide +kernel

theorem props13_4227 : (graphEndpointDecision (level13.getD 4227 dflt) && connCheck (level13.getD 4227 dflt) &&
    !graphPlanarDecision (level13.getD 4227 dflt)) = true := by
  decide +kernel

theorem props13_4228 : (graphEndpointDecision (level13.getD 4228 dflt) && connCheck (level13.getD 4228 dflt) &&
    !graphPlanarDecision (level13.getD 4228 dflt)) = true := by
  decide +kernel

theorem props13_4229 : (graphEndpointDecision (level13.getD 4229 dflt) && connCheck (level13.getD 4229 dflt) &&
    !graphPlanarDecision (level13.getD 4229 dflt)) = true := by
  decide +kernel

theorem props13_chunk422 : ∀ i ∈ List.range' 4220 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 4220 ∨ i = 4221 ∨ i = 4222 ∨ i = 4223 ∨ i = 4224 ∨ i = 4225 ∨ i = 4226 ∨ i = 4227 ∨ i = 4228 ∨ i = 4229 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_4220, props13_4221, props13_4222, props13_4223, props13_4224, props13_4225, props13_4226, props13_4227, props13_4228, props13_4229]

end SymPlGH.Paper.Census
