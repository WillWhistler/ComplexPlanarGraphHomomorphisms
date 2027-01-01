module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_1870 : (graphEndpointDecision (level13.getD 1870 dflt) && connCheck (level13.getD 1870 dflt) &&
    !graphPlanarDecision (level13.getD 1870 dflt)) = true := by
  decide +kernel

theorem props13_1871 : (graphEndpointDecision (level13.getD 1871 dflt) && connCheck (level13.getD 1871 dflt) &&
    !graphPlanarDecision (level13.getD 1871 dflt)) = true := by
  decide +kernel

theorem props13_1872 : (graphEndpointDecision (level13.getD 1872 dflt) && connCheck (level13.getD 1872 dflt) &&
    !graphPlanarDecision (level13.getD 1872 dflt)) = true := by
  decide +kernel

theorem props13_1873 : (graphEndpointDecision (level13.getD 1873 dflt) && connCheck (level13.getD 1873 dflt) &&
    !graphPlanarDecision (level13.getD 1873 dflt)) = true := by
  decide +kernel

theorem props13_1874 : (graphEndpointDecision (level13.getD 1874 dflt) && connCheck (level13.getD 1874 dflt) &&
    !graphPlanarDecision (level13.getD 1874 dflt)) = true := by
  decide +kernel

theorem props13_1875 : (graphEndpointDecision (level13.getD 1875 dflt) && connCheck (level13.getD 1875 dflt) &&
    !graphPlanarDecision (level13.getD 1875 dflt)) = true := by
  decide +kernel

theorem props13_1876 : (graphEndpointDecision (level13.getD 1876 dflt) && connCheck (level13.getD 1876 dflt) &&
    !graphPlanarDecision (level13.getD 1876 dflt)) = true := by
  decide +kernel

theorem props13_1877 : (graphEndpointDecision (level13.getD 1877 dflt) && connCheck (level13.getD 1877 dflt) &&
    !graphPlanarDecision (level13.getD 1877 dflt)) = true := by
  decide +kernel

theorem props13_1878 : (graphEndpointDecision (level13.getD 1878 dflt) && connCheck (level13.getD 1878 dflt) &&
    !graphPlanarDecision (level13.getD 1878 dflt)) = true := by
  decide +kernel

theorem props13_1879 : (graphEndpointDecision (level13.getD 1879 dflt) && connCheck (level13.getD 1879 dflt) &&
    !graphPlanarDecision (level13.getD 1879 dflt)) = true := by
  decide +kernel

theorem props13_chunk187 : ∀ i ∈ List.range' 1870 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 1870 ∨ i = 1871 ∨ i = 1872 ∨ i = 1873 ∨ i = 1874 ∨ i = 1875 ∨ i = 1876 ∨ i = 1877 ∨ i = 1878 ∨ i = 1879 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_1870, props13_1871, props13_1872, props13_1873, props13_1874, props13_1875, props13_1876, props13_1877, props13_1878, props13_1879]

end SymPlGH.Paper.Census
