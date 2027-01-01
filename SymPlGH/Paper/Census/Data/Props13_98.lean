module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_980 : (graphEndpointDecision (level13.getD 980 dflt) && connCheck (level13.getD 980 dflt) &&
    !graphPlanarDecision (level13.getD 980 dflt)) = true := by
  decide +kernel

theorem props13_981 : (graphEndpointDecision (level13.getD 981 dflt) && connCheck (level13.getD 981 dflt) &&
    !graphPlanarDecision (level13.getD 981 dflt)) = true := by
  decide +kernel

theorem props13_982 : (graphEndpointDecision (level13.getD 982 dflt) && connCheck (level13.getD 982 dflt) &&
    !graphPlanarDecision (level13.getD 982 dflt)) = true := by
  decide +kernel

theorem props13_983 : (graphEndpointDecision (level13.getD 983 dflt) && connCheck (level13.getD 983 dflt) &&
    !graphPlanarDecision (level13.getD 983 dflt)) = true := by
  decide +kernel

theorem props13_984 : (graphEndpointDecision (level13.getD 984 dflt) && connCheck (level13.getD 984 dflt) &&
    !graphPlanarDecision (level13.getD 984 dflt)) = true := by
  decide +kernel

theorem props13_985 : (graphEndpointDecision (level13.getD 985 dflt) && connCheck (level13.getD 985 dflt) &&
    !graphPlanarDecision (level13.getD 985 dflt)) = true := by
  decide +kernel

theorem props13_986 : (graphEndpointDecision (level13.getD 986 dflt) && connCheck (level13.getD 986 dflt) &&
    !graphPlanarDecision (level13.getD 986 dflt)) = true := by
  decide +kernel

theorem props13_987 : (graphEndpointDecision (level13.getD 987 dflt) && connCheck (level13.getD 987 dflt) &&
    !graphPlanarDecision (level13.getD 987 dflt)) = true := by
  decide +kernel

theorem props13_988 : (graphEndpointDecision (level13.getD 988 dflt) && connCheck (level13.getD 988 dflt) &&
    !graphPlanarDecision (level13.getD 988 dflt)) = true := by
  decide +kernel

theorem props13_989 : (graphEndpointDecision (level13.getD 989 dflt) && connCheck (level13.getD 989 dflt) &&
    !graphPlanarDecision (level13.getD 989 dflt)) = true := by
  decide +kernel

theorem props13_chunk98 : ∀ i ∈ List.range' 980 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 980 ∨ i = 981 ∨ i = 982 ∨ i = 983 ∨ i = 984 ∨ i = 985 ∨ i = 986 ∨ i = 987 ∨ i = 988 ∨ i = 989 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_980, props13_981, props13_982, props13_983, props13_984, props13_985, props13_986, props13_987, props13_988, props13_989]

end SymPlGH.Paper.Census
