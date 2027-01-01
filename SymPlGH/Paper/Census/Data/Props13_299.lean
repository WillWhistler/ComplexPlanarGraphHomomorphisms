module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_2990 : (graphEndpointDecision (level13.getD 2990 dflt) && connCheck (level13.getD 2990 dflt) &&
    !graphPlanarDecision (level13.getD 2990 dflt)) = true := by
  decide +kernel

theorem props13_2991 : (graphEndpointDecision (level13.getD 2991 dflt) && connCheck (level13.getD 2991 dflt) &&
    !graphPlanarDecision (level13.getD 2991 dflt)) = true := by
  decide +kernel

theorem props13_2992 : (graphEndpointDecision (level13.getD 2992 dflt) && connCheck (level13.getD 2992 dflt) &&
    !graphPlanarDecision (level13.getD 2992 dflt)) = true := by
  decide +kernel

theorem props13_2993 : (graphEndpointDecision (level13.getD 2993 dflt) && connCheck (level13.getD 2993 dflt) &&
    !graphPlanarDecision (level13.getD 2993 dflt)) = true := by
  decide +kernel

theorem props13_2994 : (graphEndpointDecision (level13.getD 2994 dflt) && connCheck (level13.getD 2994 dflt) &&
    !graphPlanarDecision (level13.getD 2994 dflt)) = true := by
  decide +kernel

theorem props13_2995 : (graphEndpointDecision (level13.getD 2995 dflt) && connCheck (level13.getD 2995 dflt) &&
    !graphPlanarDecision (level13.getD 2995 dflt)) = true := by
  decide +kernel

theorem props13_2996 : (graphEndpointDecision (level13.getD 2996 dflt) && connCheck (level13.getD 2996 dflt) &&
    !graphPlanarDecision (level13.getD 2996 dflt)) = true := by
  decide +kernel

theorem props13_2997 : (graphEndpointDecision (level13.getD 2997 dflt) && connCheck (level13.getD 2997 dflt) &&
    !graphPlanarDecision (level13.getD 2997 dflt)) = true := by
  decide +kernel

theorem props13_2998 : (graphEndpointDecision (level13.getD 2998 dflt) && connCheck (level13.getD 2998 dflt) &&
    !graphPlanarDecision (level13.getD 2998 dflt)) = true := by
  decide +kernel

theorem props13_2999 : (graphEndpointDecision (level13.getD 2999 dflt) && connCheck (level13.getD 2999 dflt) &&
    !graphPlanarDecision (level13.getD 2999 dflt)) = true := by
  decide +kernel

theorem props13_chunk299 : ∀ i ∈ List.range' 2990 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 2990 ∨ i = 2991 ∨ i = 2992 ∨ i = 2993 ∨ i = 2994 ∨ i = 2995 ∨ i = 2996 ∨ i = 2997 ∨ i = 2998 ∨ i = 2999 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_2990, props13_2991, props13_2992, props13_2993, props13_2994, props13_2995, props13_2996, props13_2997, props13_2998, props13_2999]

end SymPlGH.Paper.Census
