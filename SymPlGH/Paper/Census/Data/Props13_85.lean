module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_850 : (graphEndpointDecision (level13.getD 850 dflt) && connCheck (level13.getD 850 dflt) &&
    !graphPlanarDecision (level13.getD 850 dflt)) = true := by
  decide +kernel

theorem props13_851 : (graphEndpointDecision (level13.getD 851 dflt) && connCheck (level13.getD 851 dflt) &&
    !graphPlanarDecision (level13.getD 851 dflt)) = true := by
  decide +kernel

theorem props13_852 : (graphEndpointDecision (level13.getD 852 dflt) && connCheck (level13.getD 852 dflt) &&
    !graphPlanarDecision (level13.getD 852 dflt)) = true := by
  decide +kernel

theorem props13_853 : (graphEndpointDecision (level13.getD 853 dflt) && connCheck (level13.getD 853 dflt) &&
    !graphPlanarDecision (level13.getD 853 dflt)) = true := by
  decide +kernel

theorem props13_854 : (graphEndpointDecision (level13.getD 854 dflt) && connCheck (level13.getD 854 dflt) &&
    !graphPlanarDecision (level13.getD 854 dflt)) = true := by
  decide +kernel

theorem props13_855 : (graphEndpointDecision (level13.getD 855 dflt) && connCheck (level13.getD 855 dflt) &&
    !graphPlanarDecision (level13.getD 855 dflt)) = true := by
  decide +kernel

theorem props13_856 : (graphEndpointDecision (level13.getD 856 dflt) && connCheck (level13.getD 856 dflt) &&
    !graphPlanarDecision (level13.getD 856 dflt)) = true := by
  decide +kernel

theorem props13_857 : (graphEndpointDecision (level13.getD 857 dflt) && connCheck (level13.getD 857 dflt) &&
    !graphPlanarDecision (level13.getD 857 dflt)) = true := by
  decide +kernel

theorem props13_858 : (graphEndpointDecision (level13.getD 858 dflt) && connCheck (level13.getD 858 dflt) &&
    !graphPlanarDecision (level13.getD 858 dflt)) = true := by
  decide +kernel

theorem props13_859 : (graphEndpointDecision (level13.getD 859 dflt) && connCheck (level13.getD 859 dflt) &&
    !graphPlanarDecision (level13.getD 859 dflt)) = true := by
  decide +kernel

theorem props13_chunk85 : ∀ i ∈ List.range' 850 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 850 ∨ i = 851 ∨ i = 852 ∨ i = 853 ∨ i = 854 ∨ i = 855 ∨ i = 856 ∨ i = 857 ∨ i = 858 ∨ i = 859 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_850, props13_851, props13_852, props13_853, props13_854, props13_855, props13_856, props13_857, props13_858, props13_859]

end SymPlGH.Paper.Census
