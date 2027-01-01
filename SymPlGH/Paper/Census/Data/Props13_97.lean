module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_970 : (graphEndpointDecision (level13.getD 970 dflt) && connCheck (level13.getD 970 dflt) &&
    !graphPlanarDecision (level13.getD 970 dflt)) = true := by
  decide +kernel

theorem props13_971 : (graphEndpointDecision (level13.getD 971 dflt) && connCheck (level13.getD 971 dflt) &&
    !graphPlanarDecision (level13.getD 971 dflt)) = true := by
  decide +kernel

theorem props13_972 : (graphEndpointDecision (level13.getD 972 dflt) && connCheck (level13.getD 972 dflt) &&
    !graphPlanarDecision (level13.getD 972 dflt)) = true := by
  decide +kernel

theorem props13_973 : (graphEndpointDecision (level13.getD 973 dflt) && connCheck (level13.getD 973 dflt) &&
    !graphPlanarDecision (level13.getD 973 dflt)) = true := by
  decide +kernel

theorem props13_974 : (graphEndpointDecision (level13.getD 974 dflt) && connCheck (level13.getD 974 dflt) &&
    !graphPlanarDecision (level13.getD 974 dflt)) = true := by
  decide +kernel

theorem props13_975 : (graphEndpointDecision (level13.getD 975 dflt) && connCheck (level13.getD 975 dflt) &&
    !graphPlanarDecision (level13.getD 975 dflt)) = true := by
  decide +kernel

theorem props13_976 : (graphEndpointDecision (level13.getD 976 dflt) && connCheck (level13.getD 976 dflt) &&
    !graphPlanarDecision (level13.getD 976 dflt)) = true := by
  decide +kernel

theorem props13_977 : (graphEndpointDecision (level13.getD 977 dflt) && connCheck (level13.getD 977 dflt) &&
    !graphPlanarDecision (level13.getD 977 dflt)) = true := by
  decide +kernel

theorem props13_978 : (graphEndpointDecision (level13.getD 978 dflt) && connCheck (level13.getD 978 dflt) &&
    !graphPlanarDecision (level13.getD 978 dflt)) = true := by
  decide +kernel

theorem props13_979 : (graphEndpointDecision (level13.getD 979 dflt) && connCheck (level13.getD 979 dflt) &&
    !graphPlanarDecision (level13.getD 979 dflt)) = true := by
  decide +kernel

theorem props13_chunk97 : ∀ i ∈ List.range' 970 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 970 ∨ i = 971 ∨ i = 972 ∨ i = 973 ∨ i = 974 ∨ i = 975 ∨ i = 976 ∨ i = 977 ∨ i = 978 ∨ i = 979 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_970, props13_971, props13_972, props13_973, props13_974, props13_975, props13_976, props13_977, props13_978, props13_979]

end SymPlGH.Paper.Census
