module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_880 : (graphEndpointDecision (level13.getD 880 dflt) && connCheck (level13.getD 880 dflt) &&
    !graphPlanarDecision (level13.getD 880 dflt)) = true := by
  decide +kernel

theorem props13_881 : (graphEndpointDecision (level13.getD 881 dflt) && connCheck (level13.getD 881 dflt) &&
    !graphPlanarDecision (level13.getD 881 dflt)) = true := by
  decide +kernel

theorem props13_882 : (graphEndpointDecision (level13.getD 882 dflt) && connCheck (level13.getD 882 dflt) &&
    !graphPlanarDecision (level13.getD 882 dflt)) = true := by
  decide +kernel

theorem props13_883 : (graphEndpointDecision (level13.getD 883 dflt) && connCheck (level13.getD 883 dflt) &&
    !graphPlanarDecision (level13.getD 883 dflt)) = true := by
  decide +kernel

theorem props13_884 : (graphEndpointDecision (level13.getD 884 dflt) && connCheck (level13.getD 884 dflt) &&
    !graphPlanarDecision (level13.getD 884 dflt)) = true := by
  decide +kernel

theorem props13_885 : (graphEndpointDecision (level13.getD 885 dflt) && connCheck (level13.getD 885 dflt) &&
    !graphPlanarDecision (level13.getD 885 dflt)) = true := by
  decide +kernel

theorem props13_886 : (graphEndpointDecision (level13.getD 886 dflt) && connCheck (level13.getD 886 dflt) &&
    !graphPlanarDecision (level13.getD 886 dflt)) = true := by
  decide +kernel

theorem props13_887 : (graphEndpointDecision (level13.getD 887 dflt) && connCheck (level13.getD 887 dflt) &&
    !graphPlanarDecision (level13.getD 887 dflt)) = true := by
  decide +kernel

theorem props13_888 : (graphEndpointDecision (level13.getD 888 dflt) && connCheck (level13.getD 888 dflt) &&
    !graphPlanarDecision (level13.getD 888 dflt)) = true := by
  decide +kernel

theorem props13_889 : (graphEndpointDecision (level13.getD 889 dflt) && connCheck (level13.getD 889 dflt) &&
    !graphPlanarDecision (level13.getD 889 dflt)) = true := by
  decide +kernel

theorem props13_chunk88 : ∀ i ∈ List.range' 880 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 880 ∨ i = 881 ∨ i = 882 ∨ i = 883 ∨ i = 884 ∨ i = 885 ∨ i = 886 ∨ i = 887 ∨ i = 888 ∨ i = 889 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_880, props13_881, props13_882, props13_883, props13_884, props13_885, props13_886, props13_887, props13_888, props13_889]

end SymPlGH.Paper.Census
