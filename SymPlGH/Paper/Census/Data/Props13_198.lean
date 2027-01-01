module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_1980 : (graphEndpointDecision (level13.getD 1980 dflt) && connCheck (level13.getD 1980 dflt) &&
    !graphPlanarDecision (level13.getD 1980 dflt)) = true := by
  decide +kernel

theorem props13_1981 : (graphEndpointDecision (level13.getD 1981 dflt) && connCheck (level13.getD 1981 dflt) &&
    !graphPlanarDecision (level13.getD 1981 dflt)) = true := by
  decide +kernel

theorem props13_1982 : (graphEndpointDecision (level13.getD 1982 dflt) && connCheck (level13.getD 1982 dflt) &&
    !graphPlanarDecision (level13.getD 1982 dflt)) = true := by
  decide +kernel

theorem props13_1983 : (graphEndpointDecision (level13.getD 1983 dflt) && connCheck (level13.getD 1983 dflt) &&
    !graphPlanarDecision (level13.getD 1983 dflt)) = true := by
  decide +kernel

theorem props13_1984 : (graphEndpointDecision (level13.getD 1984 dflt) && connCheck (level13.getD 1984 dflt) &&
    !graphPlanarDecision (level13.getD 1984 dflt)) = true := by
  decide +kernel

theorem props13_1985 : (graphEndpointDecision (level13.getD 1985 dflt) && connCheck (level13.getD 1985 dflt) &&
    !graphPlanarDecision (level13.getD 1985 dflt)) = true := by
  decide +kernel

theorem props13_1986 : (graphEndpointDecision (level13.getD 1986 dflt) && connCheck (level13.getD 1986 dflt) &&
    !graphPlanarDecision (level13.getD 1986 dflt)) = true := by
  decide +kernel

theorem props13_1987 : (graphEndpointDecision (level13.getD 1987 dflt) && connCheck (level13.getD 1987 dflt) &&
    !graphPlanarDecision (level13.getD 1987 dflt)) = true := by
  decide +kernel

theorem props13_1988 : (graphEndpointDecision (level13.getD 1988 dflt) && connCheck (level13.getD 1988 dflt) &&
    !graphPlanarDecision (level13.getD 1988 dflt)) = true := by
  decide +kernel

theorem props13_1989 : (graphEndpointDecision (level13.getD 1989 dflt) && connCheck (level13.getD 1989 dflt) &&
    !graphPlanarDecision (level13.getD 1989 dflt)) = true := by
  decide +kernel

theorem props13_chunk198 : ∀ i ∈ List.range' 1980 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 1980 ∨ i = 1981 ∨ i = 1982 ∨ i = 1983 ∨ i = 1984 ∨ i = 1985 ∨ i = 1986 ∨ i = 1987 ∨ i = 1988 ∨ i = 1989 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_1980, props13_1981, props13_1982, props13_1983, props13_1984, props13_1985, props13_1986, props13_1987, props13_1988, props13_1989]

end SymPlGH.Paper.Census
