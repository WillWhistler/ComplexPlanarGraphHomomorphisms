module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_70 : (graphEndpointDecision (level13.getD 70 dflt) && connCheck (level13.getD 70 dflt) &&
    !graphPlanarDecision (level13.getD 70 dflt)) = true := by
  decide +kernel

theorem props13_71 : (graphEndpointDecision (level13.getD 71 dflt) && connCheck (level13.getD 71 dflt) &&
    !graphPlanarDecision (level13.getD 71 dflt)) = true := by
  decide +kernel

theorem props13_72 : (graphEndpointDecision (level13.getD 72 dflt) && connCheck (level13.getD 72 dflt) &&
    !graphPlanarDecision (level13.getD 72 dflt)) = true := by
  decide +kernel

theorem props13_73 : (graphEndpointDecision (level13.getD 73 dflt) && connCheck (level13.getD 73 dflt) &&
    !graphPlanarDecision (level13.getD 73 dflt)) = true := by
  decide +kernel

theorem props13_74 : (graphEndpointDecision (level13.getD 74 dflt) && connCheck (level13.getD 74 dflt) &&
    !graphPlanarDecision (level13.getD 74 dflt)) = true := by
  decide +kernel

theorem props13_75 : (graphEndpointDecision (level13.getD 75 dflt) && connCheck (level13.getD 75 dflt) &&
    !graphPlanarDecision (level13.getD 75 dflt)) = true := by
  decide +kernel

theorem props13_76 : (graphEndpointDecision (level13.getD 76 dflt) && connCheck (level13.getD 76 dflt) &&
    !graphPlanarDecision (level13.getD 76 dflt)) = true := by
  decide +kernel

theorem props13_77 : (graphEndpointDecision (level13.getD 77 dflt) && connCheck (level13.getD 77 dflt) &&
    !graphPlanarDecision (level13.getD 77 dflt)) = true := by
  decide +kernel

theorem props13_78 : (graphEndpointDecision (level13.getD 78 dflt) && connCheck (level13.getD 78 dflt) &&
    !graphPlanarDecision (level13.getD 78 dflt)) = true := by
  decide +kernel

theorem props13_79 : (graphEndpointDecision (level13.getD 79 dflt) && connCheck (level13.getD 79 dflt) &&
    !graphPlanarDecision (level13.getD 79 dflt)) = true := by
  decide +kernel

theorem props13_chunk7 : ∀ i ∈ List.range' 70 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 70 ∨ i = 71 ∨ i = 72 ∨ i = 73 ∨ i = 74 ∨ i = 75 ∨ i = 76 ∨ i = 77 ∨ i = 78 ∨ i = 79 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_70, props13_71, props13_72, props13_73, props13_74, props13_75, props13_76, props13_77, props13_78, props13_79]

end SymPlGH.Paper.Census
