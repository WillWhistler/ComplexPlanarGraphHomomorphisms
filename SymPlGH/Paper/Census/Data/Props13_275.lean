module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_2750 : (graphEndpointDecision (level13.getD 2750 dflt) && connCheck (level13.getD 2750 dflt) &&
    !graphPlanarDecision (level13.getD 2750 dflt)) = true := by
  decide +kernel

theorem props13_2751 : (graphEndpointDecision (level13.getD 2751 dflt) && connCheck (level13.getD 2751 dflt) &&
    !graphPlanarDecision (level13.getD 2751 dflt)) = true := by
  decide +kernel

theorem props13_2752 : (graphEndpointDecision (level13.getD 2752 dflt) && connCheck (level13.getD 2752 dflt) &&
    !graphPlanarDecision (level13.getD 2752 dflt)) = true := by
  decide +kernel

theorem props13_2753 : (graphEndpointDecision (level13.getD 2753 dflt) && connCheck (level13.getD 2753 dflt) &&
    !graphPlanarDecision (level13.getD 2753 dflt)) = true := by
  decide +kernel

theorem props13_2754 : (graphEndpointDecision (level13.getD 2754 dflt) && connCheck (level13.getD 2754 dflt) &&
    !graphPlanarDecision (level13.getD 2754 dflt)) = true := by
  decide +kernel

theorem props13_2755 : (graphEndpointDecision (level13.getD 2755 dflt) && connCheck (level13.getD 2755 dflt) &&
    !graphPlanarDecision (level13.getD 2755 dflt)) = true := by
  decide +kernel

theorem props13_2756 : (graphEndpointDecision (level13.getD 2756 dflt) && connCheck (level13.getD 2756 dflt) &&
    !graphPlanarDecision (level13.getD 2756 dflt)) = true := by
  decide +kernel

theorem props13_2757 : (graphEndpointDecision (level13.getD 2757 dflt) && connCheck (level13.getD 2757 dflt) &&
    !graphPlanarDecision (level13.getD 2757 dflt)) = true := by
  decide +kernel

theorem props13_2758 : (graphEndpointDecision (level13.getD 2758 dflt) && connCheck (level13.getD 2758 dflt) &&
    !graphPlanarDecision (level13.getD 2758 dflt)) = true := by
  decide +kernel

theorem props13_2759 : (graphEndpointDecision (level13.getD 2759 dflt) && connCheck (level13.getD 2759 dflt) &&
    !graphPlanarDecision (level13.getD 2759 dflt)) = true := by
  decide +kernel

theorem props13_chunk275 : ∀ i ∈ List.range' 2750 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 2750 ∨ i = 2751 ∨ i = 2752 ∨ i = 2753 ∨ i = 2754 ∨ i = 2755 ∨ i = 2756 ∨ i = 2757 ∨ i = 2758 ∨ i = 2759 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_2750, props13_2751, props13_2752, props13_2753, props13_2754, props13_2755, props13_2756, props13_2757, props13_2758, props13_2759]

end SymPlGH.Paper.Census
