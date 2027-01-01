module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_3910 : (graphEndpointDecision (level13.getD 3910 dflt) && connCheck (level13.getD 3910 dflt) &&
    !graphPlanarDecision (level13.getD 3910 dflt)) = true := by
  decide +kernel

theorem props13_3911 : (graphEndpointDecision (level13.getD 3911 dflt) && connCheck (level13.getD 3911 dflt) &&
    !graphPlanarDecision (level13.getD 3911 dflt)) = true := by
  decide +kernel

theorem props13_3912 : (graphEndpointDecision (level13.getD 3912 dflt) && connCheck (level13.getD 3912 dflt) &&
    !graphPlanarDecision (level13.getD 3912 dflt)) = true := by
  decide +kernel

theorem props13_3913 : (graphEndpointDecision (level13.getD 3913 dflt) && connCheck (level13.getD 3913 dflt) &&
    !graphPlanarDecision (level13.getD 3913 dflt)) = true := by
  decide +kernel

theorem props13_3914 : (graphEndpointDecision (level13.getD 3914 dflt) && connCheck (level13.getD 3914 dflt) &&
    !graphPlanarDecision (level13.getD 3914 dflt)) = true := by
  decide +kernel

theorem props13_3915 : (graphEndpointDecision (level13.getD 3915 dflt) && connCheck (level13.getD 3915 dflt) &&
    !graphPlanarDecision (level13.getD 3915 dflt)) = true := by
  decide +kernel

theorem props13_3916 : (graphEndpointDecision (level13.getD 3916 dflt) && connCheck (level13.getD 3916 dflt) &&
    !graphPlanarDecision (level13.getD 3916 dflt)) = true := by
  decide +kernel

theorem props13_3917 : (graphEndpointDecision (level13.getD 3917 dflt) && connCheck (level13.getD 3917 dflt) &&
    !graphPlanarDecision (level13.getD 3917 dflt)) = true := by
  decide +kernel

theorem props13_3918 : (graphEndpointDecision (level13.getD 3918 dflt) && connCheck (level13.getD 3918 dflt) &&
    !graphPlanarDecision (level13.getD 3918 dflt)) = true := by
  decide +kernel

theorem props13_3919 : (graphEndpointDecision (level13.getD 3919 dflt) && connCheck (level13.getD 3919 dflt) &&
    !graphPlanarDecision (level13.getD 3919 dflt)) = true := by
  decide +kernel

theorem props13_chunk391 : ∀ i ∈ List.range' 3910 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 3910 ∨ i = 3911 ∨ i = 3912 ∨ i = 3913 ∨ i = 3914 ∨ i = 3915 ∨ i = 3916 ∨ i = 3917 ∨ i = 3918 ∨ i = 3919 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_3910, props13_3911, props13_3912, props13_3913, props13_3914, props13_3915, props13_3916, props13_3917, props13_3918, props13_3919]

end SymPlGH.Paper.Census
