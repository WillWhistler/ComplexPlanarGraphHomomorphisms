module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_1820 : (graphEndpointDecision (level13.getD 1820 dflt) && connCheck (level13.getD 1820 dflt) &&
    !graphPlanarDecision (level13.getD 1820 dflt)) = true := by
  decide +kernel

theorem props13_1821 : (graphEndpointDecision (level13.getD 1821 dflt) && connCheck (level13.getD 1821 dflt) &&
    !graphPlanarDecision (level13.getD 1821 dflt)) = true := by
  decide +kernel

theorem props13_1822 : (graphEndpointDecision (level13.getD 1822 dflt) && connCheck (level13.getD 1822 dflt) &&
    !graphPlanarDecision (level13.getD 1822 dflt)) = true := by
  decide +kernel

theorem props13_1823 : (graphEndpointDecision (level13.getD 1823 dflt) && connCheck (level13.getD 1823 dflt) &&
    !graphPlanarDecision (level13.getD 1823 dflt)) = true := by
  decide +kernel

theorem props13_1824 : (graphEndpointDecision (level13.getD 1824 dflt) && connCheck (level13.getD 1824 dflt) &&
    !graphPlanarDecision (level13.getD 1824 dflt)) = true := by
  decide +kernel

theorem props13_1825 : (graphEndpointDecision (level13.getD 1825 dflt) && connCheck (level13.getD 1825 dflt) &&
    !graphPlanarDecision (level13.getD 1825 dflt)) = true := by
  decide +kernel

theorem props13_1826 : (graphEndpointDecision (level13.getD 1826 dflt) && connCheck (level13.getD 1826 dflt) &&
    !graphPlanarDecision (level13.getD 1826 dflt)) = true := by
  decide +kernel

theorem props13_1827 : (graphEndpointDecision (level13.getD 1827 dflt) && connCheck (level13.getD 1827 dflt) &&
    !graphPlanarDecision (level13.getD 1827 dflt)) = true := by
  decide +kernel

theorem props13_1828 : (graphEndpointDecision (level13.getD 1828 dflt) && connCheck (level13.getD 1828 dflt) &&
    !graphPlanarDecision (level13.getD 1828 dflt)) = true := by
  decide +kernel

theorem props13_1829 : (graphEndpointDecision (level13.getD 1829 dflt) && connCheck (level13.getD 1829 dflt) &&
    !graphPlanarDecision (level13.getD 1829 dflt)) = true := by
  decide +kernel

theorem props13_chunk182 : ∀ i ∈ List.range' 1820 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 1820 ∨ i = 1821 ∨ i = 1822 ∨ i = 1823 ∨ i = 1824 ∨ i = 1825 ∨ i = 1826 ∨ i = 1827 ∨ i = 1828 ∨ i = 1829 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_1820, props13_1821, props13_1822, props13_1823, props13_1824, props13_1825, props13_1826, props13_1827, props13_1828, props13_1829]

end SymPlGH.Paper.Census
