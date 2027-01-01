module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_4000 : (graphEndpointDecision (level13.getD 4000 dflt) && connCheck (level13.getD 4000 dflt) &&
    !graphPlanarDecision (level13.getD 4000 dflt)) = true := by
  decide +kernel

theorem props13_4001 : (graphEndpointDecision (level13.getD 4001 dflt) && connCheck (level13.getD 4001 dflt) &&
    !graphPlanarDecision (level13.getD 4001 dflt)) = true := by
  decide +kernel

theorem props13_4002 : (graphEndpointDecision (level13.getD 4002 dflt) && connCheck (level13.getD 4002 dflt) &&
    !graphPlanarDecision (level13.getD 4002 dflt)) = true := by
  decide +kernel

theorem props13_4003 : (graphEndpointDecision (level13.getD 4003 dflt) && connCheck (level13.getD 4003 dflt) &&
    !graphPlanarDecision (level13.getD 4003 dflt)) = true := by
  decide +kernel

theorem props13_4004 : (graphEndpointDecision (level13.getD 4004 dflt) && connCheck (level13.getD 4004 dflt) &&
    !graphPlanarDecision (level13.getD 4004 dflt)) = true := by
  decide +kernel

theorem props13_4005 : (graphEndpointDecision (level13.getD 4005 dflt) && connCheck (level13.getD 4005 dflt) &&
    !graphPlanarDecision (level13.getD 4005 dflt)) = true := by
  decide +kernel

theorem props13_4006 : (graphEndpointDecision (level13.getD 4006 dflt) && connCheck (level13.getD 4006 dflt) &&
    !graphPlanarDecision (level13.getD 4006 dflt)) = true := by
  decide +kernel

theorem props13_4007 : (graphEndpointDecision (level13.getD 4007 dflt) && connCheck (level13.getD 4007 dflt) &&
    !graphPlanarDecision (level13.getD 4007 dflt)) = true := by
  decide +kernel

theorem props13_4008 : (graphEndpointDecision (level13.getD 4008 dflt) && connCheck (level13.getD 4008 dflt) &&
    !graphPlanarDecision (level13.getD 4008 dflt)) = true := by
  decide +kernel

theorem props13_4009 : (graphEndpointDecision (level13.getD 4009 dflt) && connCheck (level13.getD 4009 dflt) &&
    !graphPlanarDecision (level13.getD 4009 dflt)) = true := by
  decide +kernel

theorem props13_chunk400 : ∀ i ∈ List.range' 4000 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 4000 ∨ i = 4001 ∨ i = 4002 ∨ i = 4003 ∨ i = 4004 ∨ i = 4005 ∨ i = 4006 ∨ i = 4007 ∨ i = 4008 ∨ i = 4009 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_4000, props13_4001, props13_4002, props13_4003, props13_4004, props13_4005, props13_4006, props13_4007, props13_4008, props13_4009]

end SymPlGH.Paper.Census
