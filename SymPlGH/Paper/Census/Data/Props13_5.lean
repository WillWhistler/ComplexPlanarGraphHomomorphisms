module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_50 : (graphEndpointDecision (level13.getD 50 dflt) && connCheck (level13.getD 50 dflt) &&
    !graphPlanarDecision (level13.getD 50 dflt)) = true := by
  decide +kernel

theorem props13_51 : (graphEndpointDecision (level13.getD 51 dflt) && connCheck (level13.getD 51 dflt) &&
    !graphPlanarDecision (level13.getD 51 dflt)) = true := by
  decide +kernel

theorem props13_52 : (graphEndpointDecision (level13.getD 52 dflt) && connCheck (level13.getD 52 dflt) &&
    !graphPlanarDecision (level13.getD 52 dflt)) = true := by
  decide +kernel

theorem props13_53 : (graphEndpointDecision (level13.getD 53 dflt) && connCheck (level13.getD 53 dflt) &&
    !graphPlanarDecision (level13.getD 53 dflt)) = true := by
  decide +kernel

theorem props13_54 : (graphEndpointDecision (level13.getD 54 dflt) && connCheck (level13.getD 54 dflt) &&
    !graphPlanarDecision (level13.getD 54 dflt)) = true := by
  decide +kernel

theorem props13_55 : (graphEndpointDecision (level13.getD 55 dflt) && connCheck (level13.getD 55 dflt) &&
    !graphPlanarDecision (level13.getD 55 dflt)) = true := by
  decide +kernel

theorem props13_56 : (graphEndpointDecision (level13.getD 56 dflt) && connCheck (level13.getD 56 dflt) &&
    !graphPlanarDecision (level13.getD 56 dflt)) = true := by
  decide +kernel

theorem props13_57 : (graphEndpointDecision (level13.getD 57 dflt) && connCheck (level13.getD 57 dflt) &&
    !graphPlanarDecision (level13.getD 57 dflt)) = true := by
  decide +kernel

theorem props13_58 : (graphEndpointDecision (level13.getD 58 dflt) && connCheck (level13.getD 58 dflt) &&
    !graphPlanarDecision (level13.getD 58 dflt)) = true := by
  decide +kernel

theorem props13_59 : (graphEndpointDecision (level13.getD 59 dflt) && connCheck (level13.getD 59 dflt) &&
    !graphPlanarDecision (level13.getD 59 dflt)) = true := by
  decide +kernel

theorem props13_chunk5 : ∀ i ∈ List.range' 50 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 50 ∨ i = 51 ∨ i = 52 ∨ i = 53 ∨ i = 54 ∨ i = 55 ∨ i = 56 ∨ i = 57 ∨ i = 58 ∨ i = 59 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_50, props13_51, props13_52, props13_53, props13_54, props13_55, props13_56, props13_57, props13_58, props13_59]

end SymPlGH.Paper.Census
