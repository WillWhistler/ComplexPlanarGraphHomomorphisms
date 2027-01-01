module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_3750 : (graphEndpointDecision (level13.getD 3750 dflt) && connCheck (level13.getD 3750 dflt) &&
    !graphPlanarDecision (level13.getD 3750 dflt)) = true := by
  decide +kernel

theorem props13_3751 : (graphEndpointDecision (level13.getD 3751 dflt) && connCheck (level13.getD 3751 dflt) &&
    !graphPlanarDecision (level13.getD 3751 dflt)) = true := by
  decide +kernel

theorem props13_3752 : (graphEndpointDecision (level13.getD 3752 dflt) && connCheck (level13.getD 3752 dflt) &&
    !graphPlanarDecision (level13.getD 3752 dflt)) = true := by
  decide +kernel

theorem props13_3753 : (graphEndpointDecision (level13.getD 3753 dflt) && connCheck (level13.getD 3753 dflt) &&
    !graphPlanarDecision (level13.getD 3753 dflt)) = true := by
  decide +kernel

theorem props13_3754 : (graphEndpointDecision (level13.getD 3754 dflt) && connCheck (level13.getD 3754 dflt) &&
    !graphPlanarDecision (level13.getD 3754 dflt)) = true := by
  decide +kernel

theorem props13_3755 : (graphEndpointDecision (level13.getD 3755 dflt) && connCheck (level13.getD 3755 dflt) &&
    !graphPlanarDecision (level13.getD 3755 dflt)) = true := by
  decide +kernel

theorem props13_3756 : (graphEndpointDecision (level13.getD 3756 dflt) && connCheck (level13.getD 3756 dflt) &&
    !graphPlanarDecision (level13.getD 3756 dflt)) = true := by
  decide +kernel

theorem props13_3757 : (graphEndpointDecision (level13.getD 3757 dflt) && connCheck (level13.getD 3757 dflt) &&
    !graphPlanarDecision (level13.getD 3757 dflt)) = true := by
  decide +kernel

theorem props13_3758 : (graphEndpointDecision (level13.getD 3758 dflt) && connCheck (level13.getD 3758 dflt) &&
    !graphPlanarDecision (level13.getD 3758 dflt)) = true := by
  decide +kernel

theorem props13_3759 : (graphEndpointDecision (level13.getD 3759 dflt) && connCheck (level13.getD 3759 dflt) &&
    !graphPlanarDecision (level13.getD 3759 dflt)) = true := by
  decide +kernel

theorem props13_chunk375 : ∀ i ∈ List.range' 3750 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 3750 ∨ i = 3751 ∨ i = 3752 ∨ i = 3753 ∨ i = 3754 ∨ i = 3755 ∨ i = 3756 ∨ i = 3757 ∨ i = 3758 ∨ i = 3759 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_3750, props13_3751, props13_3752, props13_3753, props13_3754, props13_3755, props13_3756, props13_3757, props13_3758, props13_3759]

end SymPlGH.Paper.Census
