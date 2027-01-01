module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_3770 : (graphEndpointDecision (level13.getD 3770 dflt) && connCheck (level13.getD 3770 dflt) &&
    !graphPlanarDecision (level13.getD 3770 dflt)) = true := by
  decide +kernel

theorem props13_3771 : (graphEndpointDecision (level13.getD 3771 dflt) && connCheck (level13.getD 3771 dflt) &&
    !graphPlanarDecision (level13.getD 3771 dflt)) = true := by
  decide +kernel

theorem props13_3772 : (graphEndpointDecision (level13.getD 3772 dflt) && connCheck (level13.getD 3772 dflt) &&
    !graphPlanarDecision (level13.getD 3772 dflt)) = true := by
  decide +kernel

theorem props13_3773 : (graphEndpointDecision (level13.getD 3773 dflt) && connCheck (level13.getD 3773 dflt) &&
    !graphPlanarDecision (level13.getD 3773 dflt)) = true := by
  decide +kernel

theorem props13_3774 : (graphEndpointDecision (level13.getD 3774 dflt) && connCheck (level13.getD 3774 dflt) &&
    !graphPlanarDecision (level13.getD 3774 dflt)) = true := by
  decide +kernel

theorem props13_3775 : (graphEndpointDecision (level13.getD 3775 dflt) && connCheck (level13.getD 3775 dflt) &&
    !graphPlanarDecision (level13.getD 3775 dflt)) = true := by
  decide +kernel

theorem props13_3776 : (graphEndpointDecision (level13.getD 3776 dflt) && connCheck (level13.getD 3776 dflt) &&
    !graphPlanarDecision (level13.getD 3776 dflt)) = true := by
  decide +kernel

theorem props13_3777 : (graphEndpointDecision (level13.getD 3777 dflt) && connCheck (level13.getD 3777 dflt) &&
    !graphPlanarDecision (level13.getD 3777 dflt)) = true := by
  decide +kernel

theorem props13_3778 : (graphEndpointDecision (level13.getD 3778 dflt) && connCheck (level13.getD 3778 dflt) &&
    !graphPlanarDecision (level13.getD 3778 dflt)) = true := by
  decide +kernel

theorem props13_3779 : (graphEndpointDecision (level13.getD 3779 dflt) && connCheck (level13.getD 3779 dflt) &&
    !graphPlanarDecision (level13.getD 3779 dflt)) = true := by
  decide +kernel

theorem props13_chunk377 : ∀ i ∈ List.range' 3770 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 3770 ∨ i = 3771 ∨ i = 3772 ∨ i = 3773 ∨ i = 3774 ∨ i = 3775 ∨ i = 3776 ∨ i = 3777 ∨ i = 3778 ∨ i = 3779 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_3770, props13_3771, props13_3772, props13_3773, props13_3774, props13_3775, props13_3776, props13_3777, props13_3778, props13_3779]

end SymPlGH.Paper.Census
