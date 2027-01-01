module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_840 : (graphEndpointDecision (level13.getD 840 dflt) && connCheck (level13.getD 840 dflt) &&
    !graphPlanarDecision (level13.getD 840 dflt)) = true := by
  decide +kernel

theorem props13_841 : (graphEndpointDecision (level13.getD 841 dflt) && connCheck (level13.getD 841 dflt) &&
    !graphPlanarDecision (level13.getD 841 dflt)) = true := by
  decide +kernel

theorem props13_842 : (graphEndpointDecision (level13.getD 842 dflt) && connCheck (level13.getD 842 dflt) &&
    !graphPlanarDecision (level13.getD 842 dflt)) = true := by
  decide +kernel

theorem props13_843 : (graphEndpointDecision (level13.getD 843 dflt) && connCheck (level13.getD 843 dflt) &&
    !graphPlanarDecision (level13.getD 843 dflt)) = true := by
  decide +kernel

theorem props13_844 : (graphEndpointDecision (level13.getD 844 dflt) && connCheck (level13.getD 844 dflt) &&
    !graphPlanarDecision (level13.getD 844 dflt)) = true := by
  decide +kernel

theorem props13_845 : (graphEndpointDecision (level13.getD 845 dflt) && connCheck (level13.getD 845 dflt) &&
    !graphPlanarDecision (level13.getD 845 dflt)) = true := by
  decide +kernel

theorem props13_846 : (graphEndpointDecision (level13.getD 846 dflt) && connCheck (level13.getD 846 dflt) &&
    !graphPlanarDecision (level13.getD 846 dflt)) = true := by
  decide +kernel

theorem props13_847 : (graphEndpointDecision (level13.getD 847 dflt) && connCheck (level13.getD 847 dflt) &&
    !graphPlanarDecision (level13.getD 847 dflt)) = true := by
  decide +kernel

theorem props13_848 : (graphEndpointDecision (level13.getD 848 dflt) && connCheck (level13.getD 848 dflt) &&
    !graphPlanarDecision (level13.getD 848 dflt)) = true := by
  decide +kernel

theorem props13_849 : (graphEndpointDecision (level13.getD 849 dflt) && connCheck (level13.getD 849 dflt) &&
    !graphPlanarDecision (level13.getD 849 dflt)) = true := by
  decide +kernel

theorem props13_chunk84 : ∀ i ∈ List.range' 840 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 840 ∨ i = 841 ∨ i = 842 ∨ i = 843 ∨ i = 844 ∨ i = 845 ∨ i = 846 ∨ i = 847 ∨ i = 848 ∨ i = 849 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_840, props13_841, props13_842, props13_843, props13_844, props13_845, props13_846, props13_847, props13_848, props13_849]

end SymPlGH.Paper.Census
