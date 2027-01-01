module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_3760 : (graphEndpointDecision (level13.getD 3760 dflt) && connCheck (level13.getD 3760 dflt) &&
    !graphPlanarDecision (level13.getD 3760 dflt)) = true := by
  decide +kernel

theorem props13_3761 : (graphEndpointDecision (level13.getD 3761 dflt) && connCheck (level13.getD 3761 dflt) &&
    !graphPlanarDecision (level13.getD 3761 dflt)) = true := by
  decide +kernel

theorem props13_3762 : (graphEndpointDecision (level13.getD 3762 dflt) && connCheck (level13.getD 3762 dflt) &&
    !graphPlanarDecision (level13.getD 3762 dflt)) = true := by
  decide +kernel

theorem props13_3763 : (graphEndpointDecision (level13.getD 3763 dflt) && connCheck (level13.getD 3763 dflt) &&
    !graphPlanarDecision (level13.getD 3763 dflt)) = true := by
  decide +kernel

theorem props13_3764 : (graphEndpointDecision (level13.getD 3764 dflt) && connCheck (level13.getD 3764 dflt) &&
    !graphPlanarDecision (level13.getD 3764 dflt)) = true := by
  decide +kernel

theorem props13_3765 : (graphEndpointDecision (level13.getD 3765 dflt) && connCheck (level13.getD 3765 dflt) &&
    !graphPlanarDecision (level13.getD 3765 dflt)) = true := by
  decide +kernel

theorem props13_3766 : (graphEndpointDecision (level13.getD 3766 dflt) && connCheck (level13.getD 3766 dflt) &&
    !graphPlanarDecision (level13.getD 3766 dflt)) = true := by
  decide +kernel

theorem props13_3767 : (graphEndpointDecision (level13.getD 3767 dflt) && connCheck (level13.getD 3767 dflt) &&
    !graphPlanarDecision (level13.getD 3767 dflt)) = true := by
  decide +kernel

theorem props13_3768 : (graphEndpointDecision (level13.getD 3768 dflt) && connCheck (level13.getD 3768 dflt) &&
    !graphPlanarDecision (level13.getD 3768 dflt)) = true := by
  decide +kernel

theorem props13_3769 : (graphEndpointDecision (level13.getD 3769 dflt) && connCheck (level13.getD 3769 dflt) &&
    !graphPlanarDecision (level13.getD 3769 dflt)) = true := by
  decide +kernel

theorem props13_chunk376 : ∀ i ∈ List.range' 3760 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 3760 ∨ i = 3761 ∨ i = 3762 ∨ i = 3763 ∨ i = 3764 ∨ i = 3765 ∨ i = 3766 ∨ i = 3767 ∨ i = 3768 ∨ i = 3769 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_3760, props13_3761, props13_3762, props13_3763, props13_3764, props13_3765, props13_3766, props13_3767, props13_3768, props13_3769]

end SymPlGH.Paper.Census
