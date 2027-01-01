module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_2710 : (graphEndpointDecision (level13.getD 2710 dflt) && connCheck (level13.getD 2710 dflt) &&
    !graphPlanarDecision (level13.getD 2710 dflt)) = true := by
  decide +kernel

theorem props13_2711 : (graphEndpointDecision (level13.getD 2711 dflt) && connCheck (level13.getD 2711 dflt) &&
    !graphPlanarDecision (level13.getD 2711 dflt)) = true := by
  decide +kernel

theorem props13_2712 : (graphEndpointDecision (level13.getD 2712 dflt) && connCheck (level13.getD 2712 dflt) &&
    !graphPlanarDecision (level13.getD 2712 dflt)) = true := by
  decide +kernel

theorem props13_2713 : (graphEndpointDecision (level13.getD 2713 dflt) && connCheck (level13.getD 2713 dflt) &&
    !graphPlanarDecision (level13.getD 2713 dflt)) = true := by
  decide +kernel

theorem props13_2714 : (graphEndpointDecision (level13.getD 2714 dflt) && connCheck (level13.getD 2714 dflt) &&
    !graphPlanarDecision (level13.getD 2714 dflt)) = true := by
  decide +kernel

theorem props13_2715 : (graphEndpointDecision (level13.getD 2715 dflt) && connCheck (level13.getD 2715 dflt) &&
    !graphPlanarDecision (level13.getD 2715 dflt)) = true := by
  decide +kernel

theorem props13_2716 : (graphEndpointDecision (level13.getD 2716 dflt) && connCheck (level13.getD 2716 dflt) &&
    !graphPlanarDecision (level13.getD 2716 dflt)) = true := by
  decide +kernel

theorem props13_2717 : (graphEndpointDecision (level13.getD 2717 dflt) && connCheck (level13.getD 2717 dflt) &&
    !graphPlanarDecision (level13.getD 2717 dflt)) = true := by
  decide +kernel

theorem props13_2718 : (graphEndpointDecision (level13.getD 2718 dflt) && connCheck (level13.getD 2718 dflt) &&
    !graphPlanarDecision (level13.getD 2718 dflt)) = true := by
  decide +kernel

theorem props13_2719 : (graphEndpointDecision (level13.getD 2719 dflt) && connCheck (level13.getD 2719 dflt) &&
    !graphPlanarDecision (level13.getD 2719 dflt)) = true := by
  decide +kernel

theorem props13_chunk271 : ∀ i ∈ List.range' 2710 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 2710 ∨ i = 2711 ∨ i = 2712 ∨ i = 2713 ∨ i = 2714 ∨ i = 2715 ∨ i = 2716 ∨ i = 2717 ∨ i = 2718 ∨ i = 2719 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_2710, props13_2711, props13_2712, props13_2713, props13_2714, props13_2715, props13_2716, props13_2717, props13_2718, props13_2719]

end SymPlGH.Paper.Census
