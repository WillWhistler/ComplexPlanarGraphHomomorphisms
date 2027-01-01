module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_4090 : (graphEndpointDecision (level13.getD 4090 dflt) && connCheck (level13.getD 4090 dflt) &&
    !graphPlanarDecision (level13.getD 4090 dflt)) = true := by
  decide +kernel

theorem props13_4091 : (graphEndpointDecision (level13.getD 4091 dflt) && connCheck (level13.getD 4091 dflt) &&
    !graphPlanarDecision (level13.getD 4091 dflt)) = true := by
  decide +kernel

theorem props13_4092 : (graphEndpointDecision (level13.getD 4092 dflt) && connCheck (level13.getD 4092 dflt) &&
    !graphPlanarDecision (level13.getD 4092 dflt)) = true := by
  decide +kernel

theorem props13_4093 : (graphEndpointDecision (level13.getD 4093 dflt) && connCheck (level13.getD 4093 dflt) &&
    !graphPlanarDecision (level13.getD 4093 dflt)) = true := by
  decide +kernel

theorem props13_4094 : (graphEndpointDecision (level13.getD 4094 dflt) && connCheck (level13.getD 4094 dflt) &&
    !graphPlanarDecision (level13.getD 4094 dflt)) = true := by
  decide +kernel

theorem props13_4095 : (graphEndpointDecision (level13.getD 4095 dflt) && connCheck (level13.getD 4095 dflt) &&
    !graphPlanarDecision (level13.getD 4095 dflt)) = true := by
  decide +kernel

theorem props13_4096 : (graphEndpointDecision (level13.getD 4096 dflt) && connCheck (level13.getD 4096 dflt) &&
    !graphPlanarDecision (level13.getD 4096 dflt)) = true := by
  decide +kernel

theorem props13_4097 : (graphEndpointDecision (level13.getD 4097 dflt) && connCheck (level13.getD 4097 dflt) &&
    !graphPlanarDecision (level13.getD 4097 dflt)) = true := by
  decide +kernel

theorem props13_4098 : (graphEndpointDecision (level13.getD 4098 dflt) && connCheck (level13.getD 4098 dflt) &&
    !graphPlanarDecision (level13.getD 4098 dflt)) = true := by
  decide +kernel

theorem props13_4099 : (graphEndpointDecision (level13.getD 4099 dflt) && connCheck (level13.getD 4099 dflt) &&
    !graphPlanarDecision (level13.getD 4099 dflt)) = true := by
  decide +kernel

theorem props13_chunk409 : ∀ i ∈ List.range' 4090 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 4090 ∨ i = 4091 ∨ i = 4092 ∨ i = 4093 ∨ i = 4094 ∨ i = 4095 ∨ i = 4096 ∨ i = 4097 ∨ i = 4098 ∨ i = 4099 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_4090, props13_4091, props13_4092, props13_4093, props13_4094, props13_4095, props13_4096, props13_4097, props13_4098, props13_4099]

end SymPlGH.Paper.Census
