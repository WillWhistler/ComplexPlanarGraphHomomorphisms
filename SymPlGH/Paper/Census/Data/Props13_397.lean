module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_3970 : (graphEndpointDecision (level13.getD 3970 dflt) && connCheck (level13.getD 3970 dflt) &&
    !graphPlanarDecision (level13.getD 3970 dflt)) = true := by
  decide +kernel

theorem props13_3971 : (graphEndpointDecision (level13.getD 3971 dflt) && connCheck (level13.getD 3971 dflt) &&
    !graphPlanarDecision (level13.getD 3971 dflt)) = true := by
  decide +kernel

theorem props13_3972 : (graphEndpointDecision (level13.getD 3972 dflt) && connCheck (level13.getD 3972 dflt) &&
    !graphPlanarDecision (level13.getD 3972 dflt)) = true := by
  decide +kernel

theorem props13_3973 : (graphEndpointDecision (level13.getD 3973 dflt) && connCheck (level13.getD 3973 dflt) &&
    !graphPlanarDecision (level13.getD 3973 dflt)) = true := by
  decide +kernel

theorem props13_3974 : (graphEndpointDecision (level13.getD 3974 dflt) && connCheck (level13.getD 3974 dflt) &&
    !graphPlanarDecision (level13.getD 3974 dflt)) = true := by
  decide +kernel

theorem props13_3975 : (graphEndpointDecision (level13.getD 3975 dflt) && connCheck (level13.getD 3975 dflt) &&
    !graphPlanarDecision (level13.getD 3975 dflt)) = true := by
  decide +kernel

theorem props13_3976 : (graphEndpointDecision (level13.getD 3976 dflt) && connCheck (level13.getD 3976 dflt) &&
    !graphPlanarDecision (level13.getD 3976 dflt)) = true := by
  decide +kernel

theorem props13_3977 : (graphEndpointDecision (level13.getD 3977 dflt) && connCheck (level13.getD 3977 dflt) &&
    !graphPlanarDecision (level13.getD 3977 dflt)) = true := by
  decide +kernel

theorem props13_3978 : (graphEndpointDecision (level13.getD 3978 dflt) && connCheck (level13.getD 3978 dflt) &&
    !graphPlanarDecision (level13.getD 3978 dflt)) = true := by
  decide +kernel

theorem props13_3979 : (graphEndpointDecision (level13.getD 3979 dflt) && connCheck (level13.getD 3979 dflt) &&
    !graphPlanarDecision (level13.getD 3979 dflt)) = true := by
  decide +kernel

theorem props13_chunk397 : ∀ i ∈ List.range' 3970 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 3970 ∨ i = 3971 ∨ i = 3972 ∨ i = 3973 ∨ i = 3974 ∨ i = 3975 ∨ i = 3976 ∨ i = 3977 ∨ i = 3978 ∨ i = 3979 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_3970, props13_3971, props13_3972, props13_3973, props13_3974, props13_3975, props13_3976, props13_3977, props13_3978, props13_3979]

end SymPlGH.Paper.Census
