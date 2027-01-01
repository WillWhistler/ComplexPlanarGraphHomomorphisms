module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_3740 : (graphEndpointDecision (level13.getD 3740 dflt) && connCheck (level13.getD 3740 dflt) &&
    !graphPlanarDecision (level13.getD 3740 dflt)) = true := by
  decide +kernel

theorem props13_3741 : (graphEndpointDecision (level13.getD 3741 dflt) && connCheck (level13.getD 3741 dflt) &&
    !graphPlanarDecision (level13.getD 3741 dflt)) = true := by
  decide +kernel

theorem props13_3742 : (graphEndpointDecision (level13.getD 3742 dflt) && connCheck (level13.getD 3742 dflt) &&
    !graphPlanarDecision (level13.getD 3742 dflt)) = true := by
  decide +kernel

theorem props13_3743 : (graphEndpointDecision (level13.getD 3743 dflt) && connCheck (level13.getD 3743 dflt) &&
    !graphPlanarDecision (level13.getD 3743 dflt)) = true := by
  decide +kernel

theorem props13_3744 : (graphEndpointDecision (level13.getD 3744 dflt) && connCheck (level13.getD 3744 dflt) &&
    !graphPlanarDecision (level13.getD 3744 dflt)) = true := by
  decide +kernel

theorem props13_3745 : (graphEndpointDecision (level13.getD 3745 dflt) && connCheck (level13.getD 3745 dflt) &&
    !graphPlanarDecision (level13.getD 3745 dflt)) = true := by
  decide +kernel

theorem props13_3746 : (graphEndpointDecision (level13.getD 3746 dflt) && connCheck (level13.getD 3746 dflt) &&
    !graphPlanarDecision (level13.getD 3746 dflt)) = true := by
  decide +kernel

theorem props13_3747 : (graphEndpointDecision (level13.getD 3747 dflt) && connCheck (level13.getD 3747 dflt) &&
    !graphPlanarDecision (level13.getD 3747 dflt)) = true := by
  decide +kernel

theorem props13_3748 : (graphEndpointDecision (level13.getD 3748 dflt) && connCheck (level13.getD 3748 dflt) &&
    !graphPlanarDecision (level13.getD 3748 dflt)) = true := by
  decide +kernel

theorem props13_3749 : (graphEndpointDecision (level13.getD 3749 dflt) && connCheck (level13.getD 3749 dflt) &&
    !graphPlanarDecision (level13.getD 3749 dflt)) = true := by
  decide +kernel

theorem props13_chunk374 : ∀ i ∈ List.range' 3740 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 3740 ∨ i = 3741 ∨ i = 3742 ∨ i = 3743 ∨ i = 3744 ∨ i = 3745 ∨ i = 3746 ∨ i = 3747 ∨ i = 3748 ∨ i = 3749 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_3740, props13_3741, props13_3742, props13_3743, props13_3744, props13_3745, props13_3746, props13_3747, props13_3748, props13_3749]

end SymPlGH.Paper.Census
