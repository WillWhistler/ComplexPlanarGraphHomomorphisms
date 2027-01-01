module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_3880 : (graphEndpointDecision (level13.getD 3880 dflt) && connCheck (level13.getD 3880 dflt) &&
    !graphPlanarDecision (level13.getD 3880 dflt)) = true := by
  decide +kernel

theorem props13_3881 : (graphEndpointDecision (level13.getD 3881 dflt) && connCheck (level13.getD 3881 dflt) &&
    !graphPlanarDecision (level13.getD 3881 dflt)) = true := by
  decide +kernel

theorem props13_3882 : (graphEndpointDecision (level13.getD 3882 dflt) && connCheck (level13.getD 3882 dflt) &&
    !graphPlanarDecision (level13.getD 3882 dflt)) = true := by
  decide +kernel

theorem props13_3883 : (graphEndpointDecision (level13.getD 3883 dflt) && connCheck (level13.getD 3883 dflt) &&
    !graphPlanarDecision (level13.getD 3883 dflt)) = true := by
  decide +kernel

theorem props13_3884 : (graphEndpointDecision (level13.getD 3884 dflt) && connCheck (level13.getD 3884 dflt) &&
    !graphPlanarDecision (level13.getD 3884 dflt)) = true := by
  decide +kernel

theorem props13_3885 : (graphEndpointDecision (level13.getD 3885 dflt) && connCheck (level13.getD 3885 dflt) &&
    !graphPlanarDecision (level13.getD 3885 dflt)) = true := by
  decide +kernel

theorem props13_3886 : (graphEndpointDecision (level13.getD 3886 dflt) && connCheck (level13.getD 3886 dflt) &&
    !graphPlanarDecision (level13.getD 3886 dflt)) = true := by
  decide +kernel

theorem props13_3887 : (graphEndpointDecision (level13.getD 3887 dflt) && connCheck (level13.getD 3887 dflt) &&
    !graphPlanarDecision (level13.getD 3887 dflt)) = true := by
  decide +kernel

theorem props13_3888 : (graphEndpointDecision (level13.getD 3888 dflt) && connCheck (level13.getD 3888 dflt) &&
    !graphPlanarDecision (level13.getD 3888 dflt)) = true := by
  decide +kernel

theorem props13_3889 : (graphEndpointDecision (level13.getD 3889 dflt) && connCheck (level13.getD 3889 dflt) &&
    !graphPlanarDecision (level13.getD 3889 dflt)) = true := by
  decide +kernel

theorem props13_chunk388 : ∀ i ∈ List.range' 3880 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 3880 ∨ i = 3881 ∨ i = 3882 ∨ i = 3883 ∨ i = 3884 ∨ i = 3885 ∨ i = 3886 ∨ i = 3887 ∨ i = 3888 ∨ i = 3889 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_3880, props13_3881, props13_3882, props13_3883, props13_3884, props13_3885, props13_3886, props13_3887, props13_3888, props13_3889]

end SymPlGH.Paper.Census
