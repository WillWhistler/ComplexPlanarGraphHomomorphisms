module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_1850 : (graphEndpointDecision (level13.getD 1850 dflt) && connCheck (level13.getD 1850 dflt) &&
    !graphPlanarDecision (level13.getD 1850 dflt)) = true := by
  decide +kernel

theorem props13_1851 : (graphEndpointDecision (level13.getD 1851 dflt) && connCheck (level13.getD 1851 dflt) &&
    !graphPlanarDecision (level13.getD 1851 dflt)) = true := by
  decide +kernel

theorem props13_1852 : (graphEndpointDecision (level13.getD 1852 dflt) && connCheck (level13.getD 1852 dflt) &&
    !graphPlanarDecision (level13.getD 1852 dflt)) = true := by
  decide +kernel

theorem props13_1853 : (graphEndpointDecision (level13.getD 1853 dflt) && connCheck (level13.getD 1853 dflt) &&
    !graphPlanarDecision (level13.getD 1853 dflt)) = true := by
  decide +kernel

theorem props13_1854 : (graphEndpointDecision (level13.getD 1854 dflt) && connCheck (level13.getD 1854 dflt) &&
    !graphPlanarDecision (level13.getD 1854 dflt)) = true := by
  decide +kernel

theorem props13_1855 : (graphEndpointDecision (level13.getD 1855 dflt) && connCheck (level13.getD 1855 dflt) &&
    !graphPlanarDecision (level13.getD 1855 dflt)) = true := by
  decide +kernel

theorem props13_1856 : (graphEndpointDecision (level13.getD 1856 dflt) && connCheck (level13.getD 1856 dflt) &&
    !graphPlanarDecision (level13.getD 1856 dflt)) = true := by
  decide +kernel

theorem props13_1857 : (graphEndpointDecision (level13.getD 1857 dflt) && connCheck (level13.getD 1857 dflt) &&
    !graphPlanarDecision (level13.getD 1857 dflt)) = true := by
  decide +kernel

theorem props13_1858 : (graphEndpointDecision (level13.getD 1858 dflt) && connCheck (level13.getD 1858 dflt) &&
    !graphPlanarDecision (level13.getD 1858 dflt)) = true := by
  decide +kernel

theorem props13_1859 : (graphEndpointDecision (level13.getD 1859 dflt) && connCheck (level13.getD 1859 dflt) &&
    !graphPlanarDecision (level13.getD 1859 dflt)) = true := by
  decide +kernel

theorem props13_chunk185 : ∀ i ∈ List.range' 1850 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 1850 ∨ i = 1851 ∨ i = 1852 ∨ i = 1853 ∨ i = 1854 ∨ i = 1855 ∨ i = 1856 ∨ i = 1857 ∨ i = 1858 ∨ i = 1859 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_1850, props13_1851, props13_1852, props13_1853, props13_1854, props13_1855, props13_1856, props13_1857, props13_1858, props13_1859]

end SymPlGH.Paper.Census
