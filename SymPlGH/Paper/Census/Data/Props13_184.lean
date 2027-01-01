module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_1840 : (graphEndpointDecision (level13.getD 1840 dflt) && connCheck (level13.getD 1840 dflt) &&
    !graphPlanarDecision (level13.getD 1840 dflt)) = true := by
  decide +kernel

theorem props13_1841 : (graphEndpointDecision (level13.getD 1841 dflt) && connCheck (level13.getD 1841 dflt) &&
    !graphPlanarDecision (level13.getD 1841 dflt)) = true := by
  decide +kernel

theorem props13_1842 : (graphEndpointDecision (level13.getD 1842 dflt) && connCheck (level13.getD 1842 dflt) &&
    !graphPlanarDecision (level13.getD 1842 dflt)) = true := by
  decide +kernel

theorem props13_1843 : (graphEndpointDecision (level13.getD 1843 dflt) && connCheck (level13.getD 1843 dflt) &&
    !graphPlanarDecision (level13.getD 1843 dflt)) = true := by
  decide +kernel

theorem props13_1844 : (graphEndpointDecision (level13.getD 1844 dflt) && connCheck (level13.getD 1844 dflt) &&
    !graphPlanarDecision (level13.getD 1844 dflt)) = true := by
  decide +kernel

theorem props13_1845 : (graphEndpointDecision (level13.getD 1845 dflt) && connCheck (level13.getD 1845 dflt) &&
    !graphPlanarDecision (level13.getD 1845 dflt)) = true := by
  decide +kernel

theorem props13_1846 : (graphEndpointDecision (level13.getD 1846 dflt) && connCheck (level13.getD 1846 dflt) &&
    !graphPlanarDecision (level13.getD 1846 dflt)) = true := by
  decide +kernel

theorem props13_1847 : (graphEndpointDecision (level13.getD 1847 dflt) && connCheck (level13.getD 1847 dflt) &&
    !graphPlanarDecision (level13.getD 1847 dflt)) = true := by
  decide +kernel

theorem props13_1848 : (graphEndpointDecision (level13.getD 1848 dflt) && connCheck (level13.getD 1848 dflt) &&
    !graphPlanarDecision (level13.getD 1848 dflt)) = true := by
  decide +kernel

theorem props13_1849 : (graphEndpointDecision (level13.getD 1849 dflt) && connCheck (level13.getD 1849 dflt) &&
    !graphPlanarDecision (level13.getD 1849 dflt)) = true := by
  decide +kernel

theorem props13_chunk184 : ∀ i ∈ List.range' 1840 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 1840 ∨ i = 1841 ∨ i = 1842 ∨ i = 1843 ∨ i = 1844 ∨ i = 1845 ∨ i = 1846 ∨ i = 1847 ∨ i = 1848 ∨ i = 1849 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_1840, props13_1841, props13_1842, props13_1843, props13_1844, props13_1845, props13_1846, props13_1847, props13_1848, props13_1849]

end SymPlGH.Paper.Census
