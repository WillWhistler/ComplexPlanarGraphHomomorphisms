module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_1890 : (graphEndpointDecision (level13.getD 1890 dflt) && connCheck (level13.getD 1890 dflt) &&
    !graphPlanarDecision (level13.getD 1890 dflt)) = true := by
  decide +kernel

theorem props13_1891 : (graphEndpointDecision (level13.getD 1891 dflt) && connCheck (level13.getD 1891 dflt) &&
    !graphPlanarDecision (level13.getD 1891 dflt)) = true := by
  decide +kernel

theorem props13_1892 : (graphEndpointDecision (level13.getD 1892 dflt) && connCheck (level13.getD 1892 dflt) &&
    !graphPlanarDecision (level13.getD 1892 dflt)) = true := by
  decide +kernel

theorem props13_1893 : (graphEndpointDecision (level13.getD 1893 dflt) && connCheck (level13.getD 1893 dflt) &&
    !graphPlanarDecision (level13.getD 1893 dflt)) = true := by
  decide +kernel

theorem props13_1894 : (graphEndpointDecision (level13.getD 1894 dflt) && connCheck (level13.getD 1894 dflt) &&
    !graphPlanarDecision (level13.getD 1894 dflt)) = true := by
  decide +kernel

theorem props13_1895 : (graphEndpointDecision (level13.getD 1895 dflt) && connCheck (level13.getD 1895 dflt) &&
    !graphPlanarDecision (level13.getD 1895 dflt)) = true := by
  decide +kernel

theorem props13_1896 : (graphEndpointDecision (level13.getD 1896 dflt) && connCheck (level13.getD 1896 dflt) &&
    !graphPlanarDecision (level13.getD 1896 dflt)) = true := by
  decide +kernel

theorem props13_1897 : (graphEndpointDecision (level13.getD 1897 dflt) && connCheck (level13.getD 1897 dflt) &&
    !graphPlanarDecision (level13.getD 1897 dflt)) = true := by
  decide +kernel

theorem props13_1898 : (graphEndpointDecision (level13.getD 1898 dflt) && connCheck (level13.getD 1898 dflt) &&
    !graphPlanarDecision (level13.getD 1898 dflt)) = true := by
  decide +kernel

theorem props13_1899 : (graphEndpointDecision (level13.getD 1899 dflt) && connCheck (level13.getD 1899 dflt) &&
    !graphPlanarDecision (level13.getD 1899 dflt)) = true := by
  decide +kernel

theorem props13_chunk189 : ∀ i ∈ List.range' 1890 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 1890 ∨ i = 1891 ∨ i = 1892 ∨ i = 1893 ∨ i = 1894 ∨ i = 1895 ∨ i = 1896 ∨ i = 1897 ∨ i = 1898 ∨ i = 1899 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_1890, props13_1891, props13_1892, props13_1893, props13_1894, props13_1895, props13_1896, props13_1897, props13_1898, props13_1899]

end SymPlGH.Paper.Census
