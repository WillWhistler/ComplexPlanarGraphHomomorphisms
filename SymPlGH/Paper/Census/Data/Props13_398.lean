module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_3980 : (graphEndpointDecision (level13.getD 3980 dflt) && connCheck (level13.getD 3980 dflt) &&
    !graphPlanarDecision (level13.getD 3980 dflt)) = true := by
  decide +kernel

theorem props13_3981 : (graphEndpointDecision (level13.getD 3981 dflt) && connCheck (level13.getD 3981 dflt) &&
    !graphPlanarDecision (level13.getD 3981 dflt)) = true := by
  decide +kernel

theorem props13_3982 : (graphEndpointDecision (level13.getD 3982 dflt) && connCheck (level13.getD 3982 dflt) &&
    !graphPlanarDecision (level13.getD 3982 dflt)) = true := by
  decide +kernel

theorem props13_3983 : (graphEndpointDecision (level13.getD 3983 dflt) && connCheck (level13.getD 3983 dflt) &&
    !graphPlanarDecision (level13.getD 3983 dflt)) = true := by
  decide +kernel

theorem props13_3984 : (graphEndpointDecision (level13.getD 3984 dflt) && connCheck (level13.getD 3984 dflt) &&
    !graphPlanarDecision (level13.getD 3984 dflt)) = true := by
  decide +kernel

theorem props13_3985 : (graphEndpointDecision (level13.getD 3985 dflt) && connCheck (level13.getD 3985 dflt) &&
    !graphPlanarDecision (level13.getD 3985 dflt)) = true := by
  decide +kernel

theorem props13_3986 : (graphEndpointDecision (level13.getD 3986 dflt) && connCheck (level13.getD 3986 dflt) &&
    !graphPlanarDecision (level13.getD 3986 dflt)) = true := by
  decide +kernel

theorem props13_3987 : (graphEndpointDecision (level13.getD 3987 dflt) && connCheck (level13.getD 3987 dflt) &&
    !graphPlanarDecision (level13.getD 3987 dflt)) = true := by
  decide +kernel

theorem props13_3988 : (graphEndpointDecision (level13.getD 3988 dflt) && connCheck (level13.getD 3988 dflt) &&
    !graphPlanarDecision (level13.getD 3988 dflt)) = true := by
  decide +kernel

theorem props13_3989 : (graphEndpointDecision (level13.getD 3989 dflt) && connCheck (level13.getD 3989 dflt) &&
    !graphPlanarDecision (level13.getD 3989 dflt)) = true := by
  decide +kernel

theorem props13_chunk398 : ∀ i ∈ List.range' 3980 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 3980 ∨ i = 3981 ∨ i = 3982 ∨ i = 3983 ∨ i = 3984 ∨ i = 3985 ∨ i = 3986 ∨ i = 3987 ∨ i = 3988 ∨ i = 3989 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_3980, props13_3981, props13_3982, props13_3983, props13_3984, props13_3985, props13_3986, props13_3987, props13_3988, props13_3989]

end SymPlGH.Paper.Census
