module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_40 : (graphEndpointDecision (level13.getD 40 dflt) && connCheck (level13.getD 40 dflt) &&
    !graphPlanarDecision (level13.getD 40 dflt)) = true := by
  decide +kernel

theorem props13_41 : (graphEndpointDecision (level13.getD 41 dflt) && connCheck (level13.getD 41 dflt) &&
    !graphPlanarDecision (level13.getD 41 dflt)) = true := by
  decide +kernel

theorem props13_42 : (graphEndpointDecision (level13.getD 42 dflt) && connCheck (level13.getD 42 dflt) &&
    !graphPlanarDecision (level13.getD 42 dflt)) = true := by
  decide +kernel

theorem props13_43 : (graphEndpointDecision (level13.getD 43 dflt) && connCheck (level13.getD 43 dflt) &&
    !graphPlanarDecision (level13.getD 43 dflt)) = true := by
  decide +kernel

theorem props13_44 : (graphEndpointDecision (level13.getD 44 dflt) && connCheck (level13.getD 44 dflt) &&
    !graphPlanarDecision (level13.getD 44 dflt)) = true := by
  decide +kernel

theorem props13_45 : (graphEndpointDecision (level13.getD 45 dflt) && connCheck (level13.getD 45 dflt) &&
    !graphPlanarDecision (level13.getD 45 dflt)) = true := by
  decide +kernel

theorem props13_46 : (graphEndpointDecision (level13.getD 46 dflt) && connCheck (level13.getD 46 dflt) &&
    !graphPlanarDecision (level13.getD 46 dflt)) = true := by
  decide +kernel

theorem props13_47 : (graphEndpointDecision (level13.getD 47 dflt) && connCheck (level13.getD 47 dflt) &&
    !graphPlanarDecision (level13.getD 47 dflt)) = true := by
  decide +kernel

theorem props13_48 : (graphEndpointDecision (level13.getD 48 dflt) && connCheck (level13.getD 48 dflt) &&
    !graphPlanarDecision (level13.getD 48 dflt)) = true := by
  decide +kernel

theorem props13_49 : (graphEndpointDecision (level13.getD 49 dflt) && connCheck (level13.getD 49 dflt) &&
    !graphPlanarDecision (level13.getD 49 dflt)) = true := by
  decide +kernel

theorem props13_chunk4 : ∀ i ∈ List.range' 40 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 ∨ i = 48 ∨ i = 49 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_40, props13_41, props13_42, props13_43, props13_44, props13_45, props13_46, props13_47, props13_48, props13_49]

end SymPlGH.Paper.Census
