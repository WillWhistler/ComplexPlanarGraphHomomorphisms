module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_710 : (graphEndpointDecision (level13.getD 710 dflt) && connCheck (level13.getD 710 dflt) &&
    !graphPlanarDecision (level13.getD 710 dflt)) = true := by
  decide +kernel

theorem props13_711 : (graphEndpointDecision (level13.getD 711 dflt) && connCheck (level13.getD 711 dflt) &&
    !graphPlanarDecision (level13.getD 711 dflt)) = true := by
  decide +kernel

theorem props13_712 : (graphEndpointDecision (level13.getD 712 dflt) && connCheck (level13.getD 712 dflt) &&
    !graphPlanarDecision (level13.getD 712 dflt)) = true := by
  decide +kernel

theorem props13_713 : (graphEndpointDecision (level13.getD 713 dflt) && connCheck (level13.getD 713 dflt) &&
    !graphPlanarDecision (level13.getD 713 dflt)) = true := by
  decide +kernel

theorem props13_714 : (graphEndpointDecision (level13.getD 714 dflt) && connCheck (level13.getD 714 dflt) &&
    !graphPlanarDecision (level13.getD 714 dflt)) = true := by
  decide +kernel

theorem props13_715 : (graphEndpointDecision (level13.getD 715 dflt) && connCheck (level13.getD 715 dflt) &&
    !graphPlanarDecision (level13.getD 715 dflt)) = true := by
  decide +kernel

theorem props13_716 : (graphEndpointDecision (level13.getD 716 dflt) && connCheck (level13.getD 716 dflt) &&
    !graphPlanarDecision (level13.getD 716 dflt)) = true := by
  decide +kernel

theorem props13_717 : (graphEndpointDecision (level13.getD 717 dflt) && connCheck (level13.getD 717 dflt) &&
    !graphPlanarDecision (level13.getD 717 dflt)) = true := by
  decide +kernel

theorem props13_718 : (graphEndpointDecision (level13.getD 718 dflt) && connCheck (level13.getD 718 dflt) &&
    !graphPlanarDecision (level13.getD 718 dflt)) = true := by
  decide +kernel

theorem props13_719 : (graphEndpointDecision (level13.getD 719 dflt) && connCheck (level13.getD 719 dflt) &&
    !graphPlanarDecision (level13.getD 719 dflt)) = true := by
  decide +kernel

theorem props13_chunk71 : ∀ i ∈ List.range' 710 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 710 ∨ i = 711 ∨ i = 712 ∨ i = 713 ∨ i = 714 ∨ i = 715 ∨ i = 716 ∨ i = 717 ∨ i = 718 ∨ i = 719 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_710, props13_711, props13_712, props13_713, props13_714, props13_715, props13_716, props13_717, props13_718, props13_719]

end SymPlGH.Paper.Census
