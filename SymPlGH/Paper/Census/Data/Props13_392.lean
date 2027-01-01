module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_3920 : (graphEndpointDecision (level13.getD 3920 dflt) && connCheck (level13.getD 3920 dflt) &&
    !graphPlanarDecision (level13.getD 3920 dflt)) = true := by
  decide +kernel

theorem props13_3921 : (graphEndpointDecision (level13.getD 3921 dflt) && connCheck (level13.getD 3921 dflt) &&
    !graphPlanarDecision (level13.getD 3921 dflt)) = true := by
  decide +kernel

theorem props13_3922 : (graphEndpointDecision (level13.getD 3922 dflt) && connCheck (level13.getD 3922 dflt) &&
    !graphPlanarDecision (level13.getD 3922 dflt)) = true := by
  decide +kernel

theorem props13_3923 : (graphEndpointDecision (level13.getD 3923 dflt) && connCheck (level13.getD 3923 dflt) &&
    !graphPlanarDecision (level13.getD 3923 dflt)) = true := by
  decide +kernel

theorem props13_3924 : (graphEndpointDecision (level13.getD 3924 dflt) && connCheck (level13.getD 3924 dflt) &&
    !graphPlanarDecision (level13.getD 3924 dflt)) = true := by
  decide +kernel

theorem props13_3925 : (graphEndpointDecision (level13.getD 3925 dflt) && connCheck (level13.getD 3925 dflt) &&
    !graphPlanarDecision (level13.getD 3925 dflt)) = true := by
  decide +kernel

theorem props13_3926 : (graphEndpointDecision (level13.getD 3926 dflt) && connCheck (level13.getD 3926 dflt) &&
    !graphPlanarDecision (level13.getD 3926 dflt)) = true := by
  decide +kernel

theorem props13_3927 : (graphEndpointDecision (level13.getD 3927 dflt) && connCheck (level13.getD 3927 dflt) &&
    !graphPlanarDecision (level13.getD 3927 dflt)) = true := by
  decide +kernel

theorem props13_3928 : (graphEndpointDecision (level13.getD 3928 dflt) && connCheck (level13.getD 3928 dflt) &&
    !graphPlanarDecision (level13.getD 3928 dflt)) = true := by
  decide +kernel

theorem props13_3929 : (graphEndpointDecision (level13.getD 3929 dflt) && connCheck (level13.getD 3929 dflt) &&
    !graphPlanarDecision (level13.getD 3929 dflt)) = true := by
  decide +kernel

theorem props13_chunk392 : ∀ i ∈ List.range' 3920 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 3920 ∨ i = 3921 ∨ i = 3922 ∨ i = 3923 ∨ i = 3924 ∨ i = 3925 ∨ i = 3926 ∨ i = 3927 ∨ i = 3928 ∨ i = 3929 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_3920, props13_3921, props13_3922, props13_3923, props13_3924, props13_3925, props13_3926, props13_3927, props13_3928, props13_3929]

end SymPlGH.Paper.Census
