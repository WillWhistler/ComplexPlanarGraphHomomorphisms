module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_3700 : (graphEndpointDecision (level13.getD 3700 dflt) && connCheck (level13.getD 3700 dflt) &&
    !graphPlanarDecision (level13.getD 3700 dflt)) = true := by
  decide +kernel

theorem props13_3701 : (graphEndpointDecision (level13.getD 3701 dflt) && connCheck (level13.getD 3701 dflt) &&
    !graphPlanarDecision (level13.getD 3701 dflt)) = true := by
  decide +kernel

theorem props13_3702 : (graphEndpointDecision (level13.getD 3702 dflt) && connCheck (level13.getD 3702 dflt) &&
    !graphPlanarDecision (level13.getD 3702 dflt)) = true := by
  decide +kernel

theorem props13_3703 : (graphEndpointDecision (level13.getD 3703 dflt) && connCheck (level13.getD 3703 dflt) &&
    !graphPlanarDecision (level13.getD 3703 dflt)) = true := by
  decide +kernel

theorem props13_3704 : (graphEndpointDecision (level13.getD 3704 dflt) && connCheck (level13.getD 3704 dflt) &&
    !graphPlanarDecision (level13.getD 3704 dflt)) = true := by
  decide +kernel

theorem props13_3705 : (graphEndpointDecision (level13.getD 3705 dflt) && connCheck (level13.getD 3705 dflt) &&
    !graphPlanarDecision (level13.getD 3705 dflt)) = true := by
  decide +kernel

theorem props13_3706 : (graphEndpointDecision (level13.getD 3706 dflt) && connCheck (level13.getD 3706 dflt) &&
    !graphPlanarDecision (level13.getD 3706 dflt)) = true := by
  decide +kernel

theorem props13_3707 : (graphEndpointDecision (level13.getD 3707 dflt) && connCheck (level13.getD 3707 dflt) &&
    !graphPlanarDecision (level13.getD 3707 dflt)) = true := by
  decide +kernel

theorem props13_3708 : (graphEndpointDecision (level13.getD 3708 dflt) && connCheck (level13.getD 3708 dflt) &&
    !graphPlanarDecision (level13.getD 3708 dflt)) = true := by
  decide +kernel

theorem props13_3709 : (graphEndpointDecision (level13.getD 3709 dflt) && connCheck (level13.getD 3709 dflt) &&
    !graphPlanarDecision (level13.getD 3709 dflt)) = true := by
  decide +kernel

theorem props13_chunk370 : ∀ i ∈ List.range' 3700 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 3700 ∨ i = 3701 ∨ i = 3702 ∨ i = 3703 ∨ i = 3704 ∨ i = 3705 ∨ i = 3706 ∨ i = 3707 ∨ i = 3708 ∨ i = 3709 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_3700, props13_3701, props13_3702, props13_3703, props13_3704, props13_3705, props13_3706, props13_3707, props13_3708, props13_3709]

end SymPlGH.Paper.Census
