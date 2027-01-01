module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_3000 : (graphEndpointDecision (level13.getD 3000 dflt) && connCheck (level13.getD 3000 dflt) &&
    !graphPlanarDecision (level13.getD 3000 dflt)) = true := by
  decide +kernel

theorem props13_3001 : (graphEndpointDecision (level13.getD 3001 dflt) && connCheck (level13.getD 3001 dflt) &&
    !graphPlanarDecision (level13.getD 3001 dflt)) = true := by
  decide +kernel

theorem props13_3002 : (graphEndpointDecision (level13.getD 3002 dflt) && connCheck (level13.getD 3002 dflt) &&
    !graphPlanarDecision (level13.getD 3002 dflt)) = true := by
  decide +kernel

theorem props13_3003 : (graphEndpointDecision (level13.getD 3003 dflt) && connCheck (level13.getD 3003 dflt) &&
    !graphPlanarDecision (level13.getD 3003 dflt)) = true := by
  decide +kernel

theorem props13_3004 : (graphEndpointDecision (level13.getD 3004 dflt) && connCheck (level13.getD 3004 dflt) &&
    !graphPlanarDecision (level13.getD 3004 dflt)) = true := by
  decide +kernel

theorem props13_3005 : (graphEndpointDecision (level13.getD 3005 dflt) && connCheck (level13.getD 3005 dflt) &&
    !graphPlanarDecision (level13.getD 3005 dflt)) = true := by
  decide +kernel

theorem props13_3006 : (graphEndpointDecision (level13.getD 3006 dflt) && connCheck (level13.getD 3006 dflt) &&
    !graphPlanarDecision (level13.getD 3006 dflt)) = true := by
  decide +kernel

theorem props13_3007 : (graphEndpointDecision (level13.getD 3007 dflt) && connCheck (level13.getD 3007 dflt) &&
    !graphPlanarDecision (level13.getD 3007 dflt)) = true := by
  decide +kernel

theorem props13_3008 : (graphEndpointDecision (level13.getD 3008 dflt) && connCheck (level13.getD 3008 dflt) &&
    !graphPlanarDecision (level13.getD 3008 dflt)) = true := by
  decide +kernel

theorem props13_3009 : (graphEndpointDecision (level13.getD 3009 dflt) && connCheck (level13.getD 3009 dflt) &&
    !graphPlanarDecision (level13.getD 3009 dflt)) = true := by
  decide +kernel

theorem props13_chunk300 : ∀ i ∈ List.range' 3000 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 3000 ∨ i = 3001 ∨ i = 3002 ∨ i = 3003 ∨ i = 3004 ∨ i = 3005 ∨ i = 3006 ∨ i = 3007 ∨ i = 3008 ∨ i = 3009 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_3000, props13_3001, props13_3002, props13_3003, props13_3004, props13_3005, props13_3006, props13_3007, props13_3008, props13_3009]

end SymPlGH.Paper.Census
