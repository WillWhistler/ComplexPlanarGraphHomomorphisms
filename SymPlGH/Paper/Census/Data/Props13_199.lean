module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_1990 : (graphEndpointDecision (level13.getD 1990 dflt) && connCheck (level13.getD 1990 dflt) &&
    !graphPlanarDecision (level13.getD 1990 dflt)) = true := by
  decide +kernel

theorem props13_1991 : (graphEndpointDecision (level13.getD 1991 dflt) && connCheck (level13.getD 1991 dflt) &&
    !graphPlanarDecision (level13.getD 1991 dflt)) = true := by
  decide +kernel

theorem props13_1992 : (graphEndpointDecision (level13.getD 1992 dflt) && connCheck (level13.getD 1992 dflt) &&
    !graphPlanarDecision (level13.getD 1992 dflt)) = true := by
  decide +kernel

theorem props13_1993 : (graphEndpointDecision (level13.getD 1993 dflt) && connCheck (level13.getD 1993 dflt) &&
    !graphPlanarDecision (level13.getD 1993 dflt)) = true := by
  decide +kernel

theorem props13_1994 : (graphEndpointDecision (level13.getD 1994 dflt) && connCheck (level13.getD 1994 dflt) &&
    !graphPlanarDecision (level13.getD 1994 dflt)) = true := by
  decide +kernel

theorem props13_1995 : (graphEndpointDecision (level13.getD 1995 dflt) && connCheck (level13.getD 1995 dflt) &&
    !graphPlanarDecision (level13.getD 1995 dflt)) = true := by
  decide +kernel

theorem props13_1996 : (graphEndpointDecision (level13.getD 1996 dflt) && connCheck (level13.getD 1996 dflt) &&
    !graphPlanarDecision (level13.getD 1996 dflt)) = true := by
  decide +kernel

theorem props13_1997 : (graphEndpointDecision (level13.getD 1997 dflt) && connCheck (level13.getD 1997 dflt) &&
    !graphPlanarDecision (level13.getD 1997 dflt)) = true := by
  decide +kernel

theorem props13_1998 : (graphEndpointDecision (level13.getD 1998 dflt) && connCheck (level13.getD 1998 dflt) &&
    !graphPlanarDecision (level13.getD 1998 dflt)) = true := by
  decide +kernel

theorem props13_1999 : (graphEndpointDecision (level13.getD 1999 dflt) && connCheck (level13.getD 1999 dflt) &&
    !graphPlanarDecision (level13.getD 1999 dflt)) = true := by
  decide +kernel

theorem props13_chunk199 : ∀ i ∈ List.range' 1990 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 1990 ∨ i = 1991 ∨ i = 1992 ∨ i = 1993 ∨ i = 1994 ∨ i = 1995 ∨ i = 1996 ∨ i = 1997 ∨ i = 1998 ∨ i = 1999 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_1990, props13_1991, props13_1992, props13_1993, props13_1994, props13_1995, props13_1996, props13_1997, props13_1998, props13_1999]

end SymPlGH.Paper.Census
