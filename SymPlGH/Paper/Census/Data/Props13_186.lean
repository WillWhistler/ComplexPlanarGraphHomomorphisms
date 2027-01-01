module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_1860 : (graphEndpointDecision (level13.getD 1860 dflt) && connCheck (level13.getD 1860 dflt) &&
    !graphPlanarDecision (level13.getD 1860 dflt)) = true := by
  decide +kernel

theorem props13_1861 : (graphEndpointDecision (level13.getD 1861 dflt) && connCheck (level13.getD 1861 dflt) &&
    !graphPlanarDecision (level13.getD 1861 dflt)) = true := by
  decide +kernel

theorem props13_1862 : (graphEndpointDecision (level13.getD 1862 dflt) && connCheck (level13.getD 1862 dflt) &&
    !graphPlanarDecision (level13.getD 1862 dflt)) = true := by
  decide +kernel

theorem props13_1863 : (graphEndpointDecision (level13.getD 1863 dflt) && connCheck (level13.getD 1863 dflt) &&
    !graphPlanarDecision (level13.getD 1863 dflt)) = true := by
  decide +kernel

theorem props13_1864 : (graphEndpointDecision (level13.getD 1864 dflt) && connCheck (level13.getD 1864 dflt) &&
    !graphPlanarDecision (level13.getD 1864 dflt)) = true := by
  decide +kernel

theorem props13_1865 : (graphEndpointDecision (level13.getD 1865 dflt) && connCheck (level13.getD 1865 dflt) &&
    !graphPlanarDecision (level13.getD 1865 dflt)) = true := by
  decide +kernel

theorem props13_1866 : (graphEndpointDecision (level13.getD 1866 dflt) && connCheck (level13.getD 1866 dflt) &&
    !graphPlanarDecision (level13.getD 1866 dflt)) = true := by
  decide +kernel

theorem props13_1867 : (graphEndpointDecision (level13.getD 1867 dflt) && connCheck (level13.getD 1867 dflt) &&
    !graphPlanarDecision (level13.getD 1867 dflt)) = true := by
  decide +kernel

theorem props13_1868 : (graphEndpointDecision (level13.getD 1868 dflt) && connCheck (level13.getD 1868 dflt) &&
    !graphPlanarDecision (level13.getD 1868 dflt)) = true := by
  decide +kernel

theorem props13_1869 : (graphEndpointDecision (level13.getD 1869 dflt) && connCheck (level13.getD 1869 dflt) &&
    !graphPlanarDecision (level13.getD 1869 dflt)) = true := by
  decide +kernel

theorem props13_chunk186 : ∀ i ∈ List.range' 1860 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 1860 ∨ i = 1861 ∨ i = 1862 ∨ i = 1863 ∨ i = 1864 ∨ i = 1865 ∨ i = 1866 ∨ i = 1867 ∨ i = 1868 ∨ i = 1869 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_1860, props13_1861, props13_1862, props13_1863, props13_1864, props13_1865, props13_1866, props13_1867, props13_1868, props13_1869]

end SymPlGH.Paper.Census
