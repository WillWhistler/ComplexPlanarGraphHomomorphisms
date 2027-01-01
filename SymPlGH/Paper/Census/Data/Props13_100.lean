module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_1000 : (graphEndpointDecision (level13.getD 1000 dflt) && connCheck (level13.getD 1000 dflt) &&
    !graphPlanarDecision (level13.getD 1000 dflt)) = true := by
  decide +kernel

theorem props13_1001 : (graphEndpointDecision (level13.getD 1001 dflt) && connCheck (level13.getD 1001 dflt) &&
    !graphPlanarDecision (level13.getD 1001 dflt)) = true := by
  decide +kernel

theorem props13_1002 : (graphEndpointDecision (level13.getD 1002 dflt) && connCheck (level13.getD 1002 dflt) &&
    !graphPlanarDecision (level13.getD 1002 dflt)) = true := by
  decide +kernel

theorem props13_1003 : (graphEndpointDecision (level13.getD 1003 dflt) && connCheck (level13.getD 1003 dflt) &&
    !graphPlanarDecision (level13.getD 1003 dflt)) = true := by
  decide +kernel

theorem props13_1004 : (graphEndpointDecision (level13.getD 1004 dflt) && connCheck (level13.getD 1004 dflt) &&
    !graphPlanarDecision (level13.getD 1004 dflt)) = true := by
  decide +kernel

theorem props13_1005 : (graphEndpointDecision (level13.getD 1005 dflt) && connCheck (level13.getD 1005 dflt) &&
    !graphPlanarDecision (level13.getD 1005 dflt)) = true := by
  decide +kernel

theorem props13_1006 : (graphEndpointDecision (level13.getD 1006 dflt) && connCheck (level13.getD 1006 dflt) &&
    !graphPlanarDecision (level13.getD 1006 dflt)) = true := by
  decide +kernel

theorem props13_1007 : (graphEndpointDecision (level13.getD 1007 dflt) && connCheck (level13.getD 1007 dflt) &&
    !graphPlanarDecision (level13.getD 1007 dflt)) = true := by
  decide +kernel

theorem props13_1008 : (graphEndpointDecision (level13.getD 1008 dflt) && connCheck (level13.getD 1008 dflt) &&
    !graphPlanarDecision (level13.getD 1008 dflt)) = true := by
  decide +kernel

theorem props13_1009 : (graphEndpointDecision (level13.getD 1009 dflt) && connCheck (level13.getD 1009 dflt) &&
    !graphPlanarDecision (level13.getD 1009 dflt)) = true := by
  decide +kernel

theorem props13_chunk100 : ∀ i ∈ List.range' 1000 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 1000 ∨ i = 1001 ∨ i = 1002 ∨ i = 1003 ∨ i = 1004 ∨ i = 1005 ∨ i = 1006 ∨ i = 1007 ∨ i = 1008 ∨ i = 1009 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_1000, props13_1001, props13_1002, props13_1003, props13_1004, props13_1005, props13_1006, props13_1007, props13_1008, props13_1009]

end SymPlGH.Paper.Census
