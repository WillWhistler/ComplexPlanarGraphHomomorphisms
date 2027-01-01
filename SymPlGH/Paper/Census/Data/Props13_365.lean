module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_3650 : (graphEndpointDecision (level13.getD 3650 dflt) && connCheck (level13.getD 3650 dflt) &&
    !graphPlanarDecision (level13.getD 3650 dflt)) = true := by
  decide +kernel

theorem props13_3651 : (graphEndpointDecision (level13.getD 3651 dflt) && connCheck (level13.getD 3651 dflt) &&
    !graphPlanarDecision (level13.getD 3651 dflt)) = true := by
  decide +kernel

theorem props13_3652 : (graphEndpointDecision (level13.getD 3652 dflt) && connCheck (level13.getD 3652 dflt) &&
    !graphPlanarDecision (level13.getD 3652 dflt)) = true := by
  decide +kernel

theorem props13_3653 : (graphEndpointDecision (level13.getD 3653 dflt) && connCheck (level13.getD 3653 dflt) &&
    !graphPlanarDecision (level13.getD 3653 dflt)) = true := by
  decide +kernel

theorem props13_3654 : (graphEndpointDecision (level13.getD 3654 dflt) && connCheck (level13.getD 3654 dflt) &&
    !graphPlanarDecision (level13.getD 3654 dflt)) = true := by
  decide +kernel

theorem props13_3655 : (graphEndpointDecision (level13.getD 3655 dflt) && connCheck (level13.getD 3655 dflt) &&
    !graphPlanarDecision (level13.getD 3655 dflt)) = true := by
  decide +kernel

theorem props13_3656 : (graphEndpointDecision (level13.getD 3656 dflt) && connCheck (level13.getD 3656 dflt) &&
    !graphPlanarDecision (level13.getD 3656 dflt)) = true := by
  decide +kernel

theorem props13_3657 : (graphEndpointDecision (level13.getD 3657 dflt) && connCheck (level13.getD 3657 dflt) &&
    !graphPlanarDecision (level13.getD 3657 dflt)) = true := by
  decide +kernel

theorem props13_3658 : (graphEndpointDecision (level13.getD 3658 dflt) && connCheck (level13.getD 3658 dflt) &&
    !graphPlanarDecision (level13.getD 3658 dflt)) = true := by
  decide +kernel

theorem props13_3659 : (graphEndpointDecision (level13.getD 3659 dflt) && connCheck (level13.getD 3659 dflt) &&
    !graphPlanarDecision (level13.getD 3659 dflt)) = true := by
  decide +kernel

theorem props13_chunk365 : ∀ i ∈ List.range' 3650 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 3650 ∨ i = 3651 ∨ i = 3652 ∨ i = 3653 ∨ i = 3654 ∨ i = 3655 ∨ i = 3656 ∨ i = 3657 ∨ i = 3658 ∨ i = 3659 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_3650, props13_3651, props13_3652, props13_3653, props13_3654, props13_3655, props13_3656, props13_3657, props13_3658, props13_3659]

end SymPlGH.Paper.Census
