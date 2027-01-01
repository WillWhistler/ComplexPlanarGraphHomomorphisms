module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_3840 : (graphEndpointDecision (level13.getD 3840 dflt) && connCheck (level13.getD 3840 dflt) &&
    !graphPlanarDecision (level13.getD 3840 dflt)) = true := by
  decide +kernel

theorem props13_3841 : (graphEndpointDecision (level13.getD 3841 dflt) && connCheck (level13.getD 3841 dflt) &&
    !graphPlanarDecision (level13.getD 3841 dflt)) = true := by
  decide +kernel

theorem props13_3842 : (graphEndpointDecision (level13.getD 3842 dflt) && connCheck (level13.getD 3842 dflt) &&
    !graphPlanarDecision (level13.getD 3842 dflt)) = true := by
  decide +kernel

theorem props13_3843 : (graphEndpointDecision (level13.getD 3843 dflt) && connCheck (level13.getD 3843 dflt) &&
    !graphPlanarDecision (level13.getD 3843 dflt)) = true := by
  decide +kernel

theorem props13_3844 : (graphEndpointDecision (level13.getD 3844 dflt) && connCheck (level13.getD 3844 dflt) &&
    !graphPlanarDecision (level13.getD 3844 dflt)) = true := by
  decide +kernel

theorem props13_3845 : (graphEndpointDecision (level13.getD 3845 dflt) && connCheck (level13.getD 3845 dflt) &&
    !graphPlanarDecision (level13.getD 3845 dflt)) = true := by
  decide +kernel

theorem props13_3846 : (graphEndpointDecision (level13.getD 3846 dflt) && connCheck (level13.getD 3846 dflt) &&
    !graphPlanarDecision (level13.getD 3846 dflt)) = true := by
  decide +kernel

theorem props13_3847 : (graphEndpointDecision (level13.getD 3847 dflt) && connCheck (level13.getD 3847 dflt) &&
    !graphPlanarDecision (level13.getD 3847 dflt)) = true := by
  decide +kernel

theorem props13_3848 : (graphEndpointDecision (level13.getD 3848 dflt) && connCheck (level13.getD 3848 dflt) &&
    !graphPlanarDecision (level13.getD 3848 dflt)) = true := by
  decide +kernel

theorem props13_3849 : (graphEndpointDecision (level13.getD 3849 dflt) && connCheck (level13.getD 3849 dflt) &&
    !graphPlanarDecision (level13.getD 3849 dflt)) = true := by
  decide +kernel

theorem props13_chunk384 : ∀ i ∈ List.range' 3840 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 3840 ∨ i = 3841 ∨ i = 3842 ∨ i = 3843 ∨ i = 3844 ∨ i = 3845 ∨ i = 3846 ∨ i = 3847 ∨ i = 3848 ∨ i = 3849 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_3840, props13_3841, props13_3842, props13_3843, props13_3844, props13_3845, props13_3846, props13_3847, props13_3848, props13_3849]

end SymPlGH.Paper.Census
