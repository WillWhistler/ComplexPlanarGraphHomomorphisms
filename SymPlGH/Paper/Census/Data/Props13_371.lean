module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_3710 : (graphEndpointDecision (level13.getD 3710 dflt) && connCheck (level13.getD 3710 dflt) &&
    !graphPlanarDecision (level13.getD 3710 dflt)) = true := by
  decide +kernel

theorem props13_3711 : (graphEndpointDecision (level13.getD 3711 dflt) && connCheck (level13.getD 3711 dflt) &&
    !graphPlanarDecision (level13.getD 3711 dflt)) = true := by
  decide +kernel

theorem props13_3712 : (graphEndpointDecision (level13.getD 3712 dflt) && connCheck (level13.getD 3712 dflt) &&
    !graphPlanarDecision (level13.getD 3712 dflt)) = true := by
  decide +kernel

theorem props13_3713 : (graphEndpointDecision (level13.getD 3713 dflt) && connCheck (level13.getD 3713 dflt) &&
    !graphPlanarDecision (level13.getD 3713 dflt)) = true := by
  decide +kernel

theorem props13_3714 : (graphEndpointDecision (level13.getD 3714 dflt) && connCheck (level13.getD 3714 dflt) &&
    !graphPlanarDecision (level13.getD 3714 dflt)) = true := by
  decide +kernel

theorem props13_3715 : (graphEndpointDecision (level13.getD 3715 dflt) && connCheck (level13.getD 3715 dflt) &&
    !graphPlanarDecision (level13.getD 3715 dflt)) = true := by
  decide +kernel

theorem props13_3716 : (graphEndpointDecision (level13.getD 3716 dflt) && connCheck (level13.getD 3716 dflt) &&
    !graphPlanarDecision (level13.getD 3716 dflt)) = true := by
  decide +kernel

theorem props13_3717 : (graphEndpointDecision (level13.getD 3717 dflt) && connCheck (level13.getD 3717 dflt) &&
    !graphPlanarDecision (level13.getD 3717 dflt)) = true := by
  decide +kernel

theorem props13_3718 : (graphEndpointDecision (level13.getD 3718 dflt) && connCheck (level13.getD 3718 dflt) &&
    !graphPlanarDecision (level13.getD 3718 dflt)) = true := by
  decide +kernel

theorem props13_3719 : (graphEndpointDecision (level13.getD 3719 dflt) && connCheck (level13.getD 3719 dflt) &&
    !graphPlanarDecision (level13.getD 3719 dflt)) = true := by
  decide +kernel

theorem props13_chunk371 : ∀ i ∈ List.range' 3710 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 3710 ∨ i = 3711 ∨ i = 3712 ∨ i = 3713 ∨ i = 3714 ∨ i = 3715 ∨ i = 3716 ∨ i = 3717 ∨ i = 3718 ∨ i = 3719 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_3710, props13_3711, props13_3712, props13_3713, props13_3714, props13_3715, props13_3716, props13_3717, props13_3718, props13_3719]

end SymPlGH.Paper.Census
