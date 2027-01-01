module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_1830 : (graphEndpointDecision (level13.getD 1830 dflt) && connCheck (level13.getD 1830 dflt) &&
    !graphPlanarDecision (level13.getD 1830 dflt)) = true := by
  decide +kernel

theorem props13_1831 : (graphEndpointDecision (level13.getD 1831 dflt) && connCheck (level13.getD 1831 dflt) &&
    !graphPlanarDecision (level13.getD 1831 dflt)) = true := by
  decide +kernel

theorem props13_1832 : (graphEndpointDecision (level13.getD 1832 dflt) && connCheck (level13.getD 1832 dflt) &&
    !graphPlanarDecision (level13.getD 1832 dflt)) = true := by
  decide +kernel

theorem props13_1833 : (graphEndpointDecision (level13.getD 1833 dflt) && connCheck (level13.getD 1833 dflt) &&
    !graphPlanarDecision (level13.getD 1833 dflt)) = true := by
  decide +kernel

theorem props13_1834 : (graphEndpointDecision (level13.getD 1834 dflt) && connCheck (level13.getD 1834 dflt) &&
    !graphPlanarDecision (level13.getD 1834 dflt)) = true := by
  decide +kernel

theorem props13_1835 : (graphEndpointDecision (level13.getD 1835 dflt) && connCheck (level13.getD 1835 dflt) &&
    !graphPlanarDecision (level13.getD 1835 dflt)) = true := by
  decide +kernel

theorem props13_1836 : (graphEndpointDecision (level13.getD 1836 dflt) && connCheck (level13.getD 1836 dflt) &&
    !graphPlanarDecision (level13.getD 1836 dflt)) = true := by
  decide +kernel

theorem props13_1837 : (graphEndpointDecision (level13.getD 1837 dflt) && connCheck (level13.getD 1837 dflt) &&
    !graphPlanarDecision (level13.getD 1837 dflt)) = true := by
  decide +kernel

theorem props13_1838 : (graphEndpointDecision (level13.getD 1838 dflt) && connCheck (level13.getD 1838 dflt) &&
    !graphPlanarDecision (level13.getD 1838 dflt)) = true := by
  decide +kernel

theorem props13_1839 : (graphEndpointDecision (level13.getD 1839 dflt) && connCheck (level13.getD 1839 dflt) &&
    !graphPlanarDecision (level13.getD 1839 dflt)) = true := by
  decide +kernel

theorem props13_chunk183 : ∀ i ∈ List.range' 1830 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 1830 ∨ i = 1831 ∨ i = 1832 ∨ i = 1833 ∨ i = 1834 ∨ i = 1835 ∨ i = 1836 ∨ i = 1837 ∨ i = 1838 ∨ i = 1839 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_1830, props13_1831, props13_1832, props13_1833, props13_1834, props13_1835, props13_1836, props13_1837, props13_1838, props13_1839]

end SymPlGH.Paper.Census
