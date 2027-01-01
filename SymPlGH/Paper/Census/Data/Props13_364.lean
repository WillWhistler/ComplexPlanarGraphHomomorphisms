module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_3640 : (graphEndpointDecision (level13.getD 3640 dflt) && connCheck (level13.getD 3640 dflt) &&
    !graphPlanarDecision (level13.getD 3640 dflt)) = true := by
  decide +kernel

theorem props13_3641 : (graphEndpointDecision (level13.getD 3641 dflt) && connCheck (level13.getD 3641 dflt) &&
    !graphPlanarDecision (level13.getD 3641 dflt)) = true := by
  decide +kernel

theorem props13_3642 : (graphEndpointDecision (level13.getD 3642 dflt) && connCheck (level13.getD 3642 dflt) &&
    !graphPlanarDecision (level13.getD 3642 dflt)) = true := by
  decide +kernel

theorem props13_3643 : (graphEndpointDecision (level13.getD 3643 dflt) && connCheck (level13.getD 3643 dflt) &&
    !graphPlanarDecision (level13.getD 3643 dflt)) = true := by
  decide +kernel

theorem props13_3644 : (graphEndpointDecision (level13.getD 3644 dflt) && connCheck (level13.getD 3644 dflt) &&
    !graphPlanarDecision (level13.getD 3644 dflt)) = true := by
  decide +kernel

theorem props13_3645 : (graphEndpointDecision (level13.getD 3645 dflt) && connCheck (level13.getD 3645 dflt) &&
    !graphPlanarDecision (level13.getD 3645 dflt)) = true := by
  decide +kernel

theorem props13_3646 : (graphEndpointDecision (level13.getD 3646 dflt) && connCheck (level13.getD 3646 dflt) &&
    !graphPlanarDecision (level13.getD 3646 dflt)) = true := by
  decide +kernel

theorem props13_3647 : (graphEndpointDecision (level13.getD 3647 dflt) && connCheck (level13.getD 3647 dflt) &&
    !graphPlanarDecision (level13.getD 3647 dflt)) = true := by
  decide +kernel

theorem props13_3648 : (graphEndpointDecision (level13.getD 3648 dflt) && connCheck (level13.getD 3648 dflt) &&
    !graphPlanarDecision (level13.getD 3648 dflt)) = true := by
  decide +kernel

theorem props13_3649 : (graphEndpointDecision (level13.getD 3649 dflt) && connCheck (level13.getD 3649 dflt) &&
    !graphPlanarDecision (level13.getD 3649 dflt)) = true := by
  decide +kernel

theorem props13_chunk364 : ∀ i ∈ List.range' 3640 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 3640 ∨ i = 3641 ∨ i = 3642 ∨ i = 3643 ∨ i = 3644 ∨ i = 3645 ∨ i = 3646 ∨ i = 3647 ∨ i = 3648 ∨ i = 3649 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_3640, props13_3641, props13_3642, props13_3643, props13_3644, props13_3645, props13_3646, props13_3647, props13_3648, props13_3649]

end SymPlGH.Paper.Census
