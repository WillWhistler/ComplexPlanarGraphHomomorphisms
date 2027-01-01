module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_910 : (graphEndpointDecision (level13.getD 910 dflt) && connCheck (level13.getD 910 dflt) &&
    !graphPlanarDecision (level13.getD 910 dflt)) = true := by
  decide +kernel

theorem props13_911 : (graphEndpointDecision (level13.getD 911 dflt) && connCheck (level13.getD 911 dflt) &&
    !graphPlanarDecision (level13.getD 911 dflt)) = true := by
  decide +kernel

theorem props13_912 : (graphEndpointDecision (level13.getD 912 dflt) && connCheck (level13.getD 912 dflt) &&
    !graphPlanarDecision (level13.getD 912 dflt)) = true := by
  decide +kernel

theorem props13_913 : (graphEndpointDecision (level13.getD 913 dflt) && connCheck (level13.getD 913 dflt) &&
    !graphPlanarDecision (level13.getD 913 dflt)) = true := by
  decide +kernel

theorem props13_914 : (graphEndpointDecision (level13.getD 914 dflt) && connCheck (level13.getD 914 dflt) &&
    !graphPlanarDecision (level13.getD 914 dflt)) = true := by
  decide +kernel

theorem props13_915 : (graphEndpointDecision (level13.getD 915 dflt) && connCheck (level13.getD 915 dflt) &&
    !graphPlanarDecision (level13.getD 915 dflt)) = true := by
  decide +kernel

theorem props13_916 : (graphEndpointDecision (level13.getD 916 dflt) && connCheck (level13.getD 916 dflt) &&
    !graphPlanarDecision (level13.getD 916 dflt)) = true := by
  decide +kernel

theorem props13_917 : (graphEndpointDecision (level13.getD 917 dflt) && connCheck (level13.getD 917 dflt) &&
    !graphPlanarDecision (level13.getD 917 dflt)) = true := by
  decide +kernel

theorem props13_918 : (graphEndpointDecision (level13.getD 918 dflt) && connCheck (level13.getD 918 dflt) &&
    !graphPlanarDecision (level13.getD 918 dflt)) = true := by
  decide +kernel

theorem props13_919 : (graphEndpointDecision (level13.getD 919 dflt) && connCheck (level13.getD 919 dflt) &&
    !graphPlanarDecision (level13.getD 919 dflt)) = true := by
  decide +kernel

theorem props13_chunk91 : ∀ i ∈ List.range' 910 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 910 ∨ i = 911 ∨ i = 912 ∨ i = 913 ∨ i = 914 ∨ i = 915 ∨ i = 916 ∨ i = 917 ∨ i = 918 ∨ i = 919 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_910, props13_911, props13_912, props13_913, props13_914, props13_915, props13_916, props13_917, props13_918, props13_919]

end SymPlGH.Paper.Census
