module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_2000 : (graphEndpointDecision (level13.getD 2000 dflt) && connCheck (level13.getD 2000 dflt) &&
    !graphPlanarDecision (level13.getD 2000 dflt)) = true := by
  decide +kernel

theorem props13_2001 : (graphEndpointDecision (level13.getD 2001 dflt) && connCheck (level13.getD 2001 dflt) &&
    !graphPlanarDecision (level13.getD 2001 dflt)) = true := by
  decide +kernel

theorem props13_2002 : (graphEndpointDecision (level13.getD 2002 dflt) && connCheck (level13.getD 2002 dflt) &&
    !graphPlanarDecision (level13.getD 2002 dflt)) = true := by
  decide +kernel

theorem props13_2003 : (graphEndpointDecision (level13.getD 2003 dflt) && connCheck (level13.getD 2003 dflt) &&
    !graphPlanarDecision (level13.getD 2003 dflt)) = true := by
  decide +kernel

theorem props13_2004 : (graphEndpointDecision (level13.getD 2004 dflt) && connCheck (level13.getD 2004 dflt) &&
    !graphPlanarDecision (level13.getD 2004 dflt)) = true := by
  decide +kernel

theorem props13_2005 : (graphEndpointDecision (level13.getD 2005 dflt) && connCheck (level13.getD 2005 dflt) &&
    !graphPlanarDecision (level13.getD 2005 dflt)) = true := by
  decide +kernel

theorem props13_2006 : (graphEndpointDecision (level13.getD 2006 dflt) && connCheck (level13.getD 2006 dflt) &&
    !graphPlanarDecision (level13.getD 2006 dflt)) = true := by
  decide +kernel

theorem props13_2007 : (graphEndpointDecision (level13.getD 2007 dflt) && connCheck (level13.getD 2007 dflt) &&
    !graphPlanarDecision (level13.getD 2007 dflt)) = true := by
  decide +kernel

theorem props13_2008 : (graphEndpointDecision (level13.getD 2008 dflt) && connCheck (level13.getD 2008 dflt) &&
    !graphPlanarDecision (level13.getD 2008 dflt)) = true := by
  decide +kernel

theorem props13_2009 : (graphEndpointDecision (level13.getD 2009 dflt) && connCheck (level13.getD 2009 dflt) &&
    !graphPlanarDecision (level13.getD 2009 dflt)) = true := by
  decide +kernel

theorem props13_chunk200 : ∀ i ∈ List.range' 2000 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 2000 ∨ i = 2001 ∨ i = 2002 ∨ i = 2003 ∨ i = 2004 ∨ i = 2005 ∨ i = 2006 ∨ i = 2007 ∨ i = 2008 ∨ i = 2009 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_2000, props13_2001, props13_2002, props13_2003, props13_2004, props13_2005, props13_2006, props13_2007, props13_2008, props13_2009]

end SymPlGH.Paper.Census
