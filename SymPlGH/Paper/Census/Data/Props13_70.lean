module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_700 : (graphEndpointDecision (level13.getD 700 dflt) && connCheck (level13.getD 700 dflt) &&
    !graphPlanarDecision (level13.getD 700 dflt)) = true := by
  decide +kernel

theorem props13_701 : (graphEndpointDecision (level13.getD 701 dflt) && connCheck (level13.getD 701 dflt) &&
    !graphPlanarDecision (level13.getD 701 dflt)) = true := by
  decide +kernel

theorem props13_702 : (graphEndpointDecision (level13.getD 702 dflt) && connCheck (level13.getD 702 dflt) &&
    !graphPlanarDecision (level13.getD 702 dflt)) = true := by
  decide +kernel

theorem props13_703 : (graphEndpointDecision (level13.getD 703 dflt) && connCheck (level13.getD 703 dflt) &&
    !graphPlanarDecision (level13.getD 703 dflt)) = true := by
  decide +kernel

theorem props13_704 : (graphEndpointDecision (level13.getD 704 dflt) && connCheck (level13.getD 704 dflt) &&
    !graphPlanarDecision (level13.getD 704 dflt)) = true := by
  decide +kernel

theorem props13_705 : (graphEndpointDecision (level13.getD 705 dflt) && connCheck (level13.getD 705 dflt) &&
    !graphPlanarDecision (level13.getD 705 dflt)) = true := by
  decide +kernel

theorem props13_706 : (graphEndpointDecision (level13.getD 706 dflt) && connCheck (level13.getD 706 dflt) &&
    !graphPlanarDecision (level13.getD 706 dflt)) = true := by
  decide +kernel

theorem props13_707 : (graphEndpointDecision (level13.getD 707 dflt) && connCheck (level13.getD 707 dflt) &&
    !graphPlanarDecision (level13.getD 707 dflt)) = true := by
  decide +kernel

theorem props13_708 : (graphEndpointDecision (level13.getD 708 dflt) && connCheck (level13.getD 708 dflt) &&
    !graphPlanarDecision (level13.getD 708 dflt)) = true := by
  decide +kernel

theorem props13_709 : (graphEndpointDecision (level13.getD 709 dflt) && connCheck (level13.getD 709 dflt) &&
    !graphPlanarDecision (level13.getD 709 dflt)) = true := by
  decide +kernel

theorem props13_chunk70 : ∀ i ∈ List.range' 700 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 700 ∨ i = 701 ∨ i = 702 ∨ i = 703 ∨ i = 704 ∨ i = 705 ∨ i = 706 ∨ i = 707 ∨ i = 708 ∨ i = 709 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_700, props13_701, props13_702, props13_703, props13_704, props13_705, props13_706, props13_707, props13_708, props13_709]

end SymPlGH.Paper.Census
