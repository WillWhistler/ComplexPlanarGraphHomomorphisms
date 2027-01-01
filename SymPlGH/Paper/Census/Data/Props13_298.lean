module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_2980 : (graphEndpointDecision (level13.getD 2980 dflt) && connCheck (level13.getD 2980 dflt) &&
    !graphPlanarDecision (level13.getD 2980 dflt)) = true := by
  decide +kernel

theorem props13_2981 : (graphEndpointDecision (level13.getD 2981 dflt) && connCheck (level13.getD 2981 dflt) &&
    !graphPlanarDecision (level13.getD 2981 dflt)) = true := by
  decide +kernel

theorem props13_2982 : (graphEndpointDecision (level13.getD 2982 dflt) && connCheck (level13.getD 2982 dflt) &&
    !graphPlanarDecision (level13.getD 2982 dflt)) = true := by
  decide +kernel

theorem props13_2983 : (graphEndpointDecision (level13.getD 2983 dflt) && connCheck (level13.getD 2983 dflt) &&
    !graphPlanarDecision (level13.getD 2983 dflt)) = true := by
  decide +kernel

theorem props13_2984 : (graphEndpointDecision (level13.getD 2984 dflt) && connCheck (level13.getD 2984 dflt) &&
    !graphPlanarDecision (level13.getD 2984 dflt)) = true := by
  decide +kernel

theorem props13_2985 : (graphEndpointDecision (level13.getD 2985 dflt) && connCheck (level13.getD 2985 dflt) &&
    !graphPlanarDecision (level13.getD 2985 dflt)) = true := by
  decide +kernel

theorem props13_2986 : (graphEndpointDecision (level13.getD 2986 dflt) && connCheck (level13.getD 2986 dflt) &&
    !graphPlanarDecision (level13.getD 2986 dflt)) = true := by
  decide +kernel

theorem props13_2987 : (graphEndpointDecision (level13.getD 2987 dflt) && connCheck (level13.getD 2987 dflt) &&
    !graphPlanarDecision (level13.getD 2987 dflt)) = true := by
  decide +kernel

theorem props13_2988 : (graphEndpointDecision (level13.getD 2988 dflt) && connCheck (level13.getD 2988 dflt) &&
    !graphPlanarDecision (level13.getD 2988 dflt)) = true := by
  decide +kernel

theorem props13_2989 : (graphEndpointDecision (level13.getD 2989 dflt) && connCheck (level13.getD 2989 dflt) &&
    !graphPlanarDecision (level13.getD 2989 dflt)) = true := by
  decide +kernel

theorem props13_chunk298 : ∀ i ∈ List.range' 2980 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 2980 ∨ i = 2981 ∨ i = 2982 ∨ i = 2983 ∨ i = 2984 ∨ i = 2985 ∨ i = 2986 ∨ i = 2987 ∨ i = 2988 ∨ i = 2989 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_2980, props13_2981, props13_2982, props13_2983, props13_2984, props13_2985, props13_2986, props13_2987, props13_2988, props13_2989]

end SymPlGH.Paper.Census
