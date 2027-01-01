module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_4050 : (graphEndpointDecision (level13.getD 4050 dflt) && connCheck (level13.getD 4050 dflt) &&
    !graphPlanarDecision (level13.getD 4050 dflt)) = true := by
  decide +kernel

theorem props13_4051 : (graphEndpointDecision (level13.getD 4051 dflt) && connCheck (level13.getD 4051 dflt) &&
    !graphPlanarDecision (level13.getD 4051 dflt)) = true := by
  decide +kernel

theorem props13_4052 : (graphEndpointDecision (level13.getD 4052 dflt) && connCheck (level13.getD 4052 dflt) &&
    !graphPlanarDecision (level13.getD 4052 dflt)) = true := by
  decide +kernel

theorem props13_4053 : (graphEndpointDecision (level13.getD 4053 dflt) && connCheck (level13.getD 4053 dflt) &&
    !graphPlanarDecision (level13.getD 4053 dflt)) = true := by
  decide +kernel

theorem props13_4054 : (graphEndpointDecision (level13.getD 4054 dflt) && connCheck (level13.getD 4054 dflt) &&
    !graphPlanarDecision (level13.getD 4054 dflt)) = true := by
  decide +kernel

theorem props13_4055 : (graphEndpointDecision (level13.getD 4055 dflt) && connCheck (level13.getD 4055 dflt) &&
    !graphPlanarDecision (level13.getD 4055 dflt)) = true := by
  decide +kernel

theorem props13_4056 : (graphEndpointDecision (level13.getD 4056 dflt) && connCheck (level13.getD 4056 dflt) &&
    !graphPlanarDecision (level13.getD 4056 dflt)) = true := by
  decide +kernel

theorem props13_4057 : (graphEndpointDecision (level13.getD 4057 dflt) && connCheck (level13.getD 4057 dflt) &&
    !graphPlanarDecision (level13.getD 4057 dflt)) = true := by
  decide +kernel

theorem props13_4058 : (graphEndpointDecision (level13.getD 4058 dflt) && connCheck (level13.getD 4058 dflt) &&
    !graphPlanarDecision (level13.getD 4058 dflt)) = true := by
  decide +kernel

theorem props13_4059 : (graphEndpointDecision (level13.getD 4059 dflt) && connCheck (level13.getD 4059 dflt) &&
    !graphPlanarDecision (level13.getD 4059 dflt)) = true := by
  decide +kernel

theorem props13_chunk405 : ∀ i ∈ List.range' 4050 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 4050 ∨ i = 4051 ∨ i = 4052 ∨ i = 4053 ∨ i = 4054 ∨ i = 4055 ∨ i = 4056 ∨ i = 4057 ∨ i = 4058 ∨ i = 4059 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_4050, props13_4051, props13_4052, props13_4053, props13_4054, props13_4055, props13_4056, props13_4057, props13_4058, props13_4059]

end SymPlGH.Paper.Census
