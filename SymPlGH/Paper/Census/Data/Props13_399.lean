module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_3990 : (graphEndpointDecision (level13.getD 3990 dflt) && connCheck (level13.getD 3990 dflt) &&
    !graphPlanarDecision (level13.getD 3990 dflt)) = true := by
  decide +kernel

theorem props13_3991 : (graphEndpointDecision (level13.getD 3991 dflt) && connCheck (level13.getD 3991 dflt) &&
    !graphPlanarDecision (level13.getD 3991 dflt)) = true := by
  decide +kernel

theorem props13_3992 : (graphEndpointDecision (level13.getD 3992 dflt) && connCheck (level13.getD 3992 dflt) &&
    !graphPlanarDecision (level13.getD 3992 dflt)) = true := by
  decide +kernel

theorem props13_3993 : (graphEndpointDecision (level13.getD 3993 dflt) && connCheck (level13.getD 3993 dflt) &&
    !graphPlanarDecision (level13.getD 3993 dflt)) = true := by
  decide +kernel

theorem props13_3994 : (graphEndpointDecision (level13.getD 3994 dflt) && connCheck (level13.getD 3994 dflt) &&
    !graphPlanarDecision (level13.getD 3994 dflt)) = true := by
  decide +kernel

theorem props13_3995 : (graphEndpointDecision (level13.getD 3995 dflt) && connCheck (level13.getD 3995 dflt) &&
    !graphPlanarDecision (level13.getD 3995 dflt)) = true := by
  decide +kernel

theorem props13_3996 : (graphEndpointDecision (level13.getD 3996 dflt) && connCheck (level13.getD 3996 dflt) &&
    !graphPlanarDecision (level13.getD 3996 dflt)) = true := by
  decide +kernel

theorem props13_3997 : (graphEndpointDecision (level13.getD 3997 dflt) && connCheck (level13.getD 3997 dflt) &&
    !graphPlanarDecision (level13.getD 3997 dflt)) = true := by
  decide +kernel

theorem props13_3998 : (graphEndpointDecision (level13.getD 3998 dflt) && connCheck (level13.getD 3998 dflt) &&
    !graphPlanarDecision (level13.getD 3998 dflt)) = true := by
  decide +kernel

theorem props13_3999 : (graphEndpointDecision (level13.getD 3999 dflt) && connCheck (level13.getD 3999 dflt) &&
    !graphPlanarDecision (level13.getD 3999 dflt)) = true := by
  decide +kernel

theorem props13_chunk399 : ∀ i ∈ List.range' 3990 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 3990 ∨ i = 3991 ∨ i = 3992 ∨ i = 3993 ∨ i = 3994 ∨ i = 3995 ∨ i = 3996 ∨ i = 3997 ∨ i = 3998 ∨ i = 3999 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_3990, props13_3991, props13_3992, props13_3993, props13_3994, props13_3995, props13_3996, props13_3997, props13_3998, props13_3999]

end SymPlGH.Paper.Census
