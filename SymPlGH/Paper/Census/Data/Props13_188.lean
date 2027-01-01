module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_1880 : (graphEndpointDecision (level13.getD 1880 dflt) && connCheck (level13.getD 1880 dflt) &&
    !graphPlanarDecision (level13.getD 1880 dflt)) = true := by
  decide +kernel

theorem props13_1881 : (graphEndpointDecision (level13.getD 1881 dflt) && connCheck (level13.getD 1881 dflt) &&
    !graphPlanarDecision (level13.getD 1881 dflt)) = true := by
  decide +kernel

theorem props13_1882 : (graphEndpointDecision (level13.getD 1882 dflt) && connCheck (level13.getD 1882 dflt) &&
    !graphPlanarDecision (level13.getD 1882 dflt)) = true := by
  decide +kernel

theorem props13_1883 : (graphEndpointDecision (level13.getD 1883 dflt) && connCheck (level13.getD 1883 dflt) &&
    !graphPlanarDecision (level13.getD 1883 dflt)) = true := by
  decide +kernel

theorem props13_1884 : (graphEndpointDecision (level13.getD 1884 dflt) && connCheck (level13.getD 1884 dflt) &&
    !graphPlanarDecision (level13.getD 1884 dflt)) = true := by
  decide +kernel

theorem props13_1885 : (graphEndpointDecision (level13.getD 1885 dflt) && connCheck (level13.getD 1885 dflt) &&
    !graphPlanarDecision (level13.getD 1885 dflt)) = true := by
  decide +kernel

theorem props13_1886 : (graphEndpointDecision (level13.getD 1886 dflt) && connCheck (level13.getD 1886 dflt) &&
    !graphPlanarDecision (level13.getD 1886 dflt)) = true := by
  decide +kernel

theorem props13_1887 : (graphEndpointDecision (level13.getD 1887 dflt) && connCheck (level13.getD 1887 dflt) &&
    !graphPlanarDecision (level13.getD 1887 dflt)) = true := by
  decide +kernel

theorem props13_1888 : (graphEndpointDecision (level13.getD 1888 dflt) && connCheck (level13.getD 1888 dflt) &&
    !graphPlanarDecision (level13.getD 1888 dflt)) = true := by
  decide +kernel

theorem props13_1889 : (graphEndpointDecision (level13.getD 1889 dflt) && connCheck (level13.getD 1889 dflt) &&
    !graphPlanarDecision (level13.getD 1889 dflt)) = true := by
  decide +kernel

theorem props13_chunk188 : ∀ i ∈ List.range' 1880 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 1880 ∨ i = 1881 ∨ i = 1882 ∨ i = 1883 ∨ i = 1884 ∨ i = 1885 ∨ i = 1886 ∨ i = 1887 ∨ i = 1888 ∨ i = 1889 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_1880, props13_1881, props13_1882, props13_1883, props13_1884, props13_1885, props13_1886, props13_1887, props13_1888, props13_1889]

end SymPlGH.Paper.Census
