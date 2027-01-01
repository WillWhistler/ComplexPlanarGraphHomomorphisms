module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_990 : (graphEndpointDecision (level13.getD 990 dflt) && connCheck (level13.getD 990 dflt) &&
    !graphPlanarDecision (level13.getD 990 dflt)) = true := by
  decide +kernel

theorem props13_991 : (graphEndpointDecision (level13.getD 991 dflt) && connCheck (level13.getD 991 dflt) &&
    !graphPlanarDecision (level13.getD 991 dflt)) = true := by
  decide +kernel

theorem props13_992 : (graphEndpointDecision (level13.getD 992 dflt) && connCheck (level13.getD 992 dflt) &&
    !graphPlanarDecision (level13.getD 992 dflt)) = true := by
  decide +kernel

theorem props13_993 : (graphEndpointDecision (level13.getD 993 dflt) && connCheck (level13.getD 993 dflt) &&
    !graphPlanarDecision (level13.getD 993 dflt)) = true := by
  decide +kernel

theorem props13_994 : (graphEndpointDecision (level13.getD 994 dflt) && connCheck (level13.getD 994 dflt) &&
    !graphPlanarDecision (level13.getD 994 dflt)) = true := by
  decide +kernel

theorem props13_995 : (graphEndpointDecision (level13.getD 995 dflt) && connCheck (level13.getD 995 dflt) &&
    !graphPlanarDecision (level13.getD 995 dflt)) = true := by
  decide +kernel

theorem props13_996 : (graphEndpointDecision (level13.getD 996 dflt) && connCheck (level13.getD 996 dflt) &&
    !graphPlanarDecision (level13.getD 996 dflt)) = true := by
  decide +kernel

theorem props13_997 : (graphEndpointDecision (level13.getD 997 dflt) && connCheck (level13.getD 997 dflt) &&
    !graphPlanarDecision (level13.getD 997 dflt)) = true := by
  decide +kernel

theorem props13_998 : (graphEndpointDecision (level13.getD 998 dflt) && connCheck (level13.getD 998 dflt) &&
    !graphPlanarDecision (level13.getD 998 dflt)) = true := by
  decide +kernel

theorem props13_999 : (graphEndpointDecision (level13.getD 999 dflt) && connCheck (level13.getD 999 dflt) &&
    !graphPlanarDecision (level13.getD 999 dflt)) = true := by
  decide +kernel

theorem props13_chunk99 : ∀ i ∈ List.range' 990 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 990 ∨ i = 991 ∨ i = 992 ∨ i = 993 ∨ i = 994 ∨ i = 995 ∨ i = 996 ∨ i = 997 ∨ i = 998 ∨ i = 999 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_990, props13_991, props13_992, props13_993, props13_994, props13_995, props13_996, props13_997, props13_998, props13_999]

end SymPlGH.Paper.Census
