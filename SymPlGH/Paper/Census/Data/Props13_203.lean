module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_2030 : (graphEndpointDecision (level13.getD 2030 dflt) && connCheck (level13.getD 2030 dflt) &&
    !graphPlanarDecision (level13.getD 2030 dflt)) = true := by
  decide +kernel

theorem props13_2031 : (graphEndpointDecision (level13.getD 2031 dflt) && connCheck (level13.getD 2031 dflt) &&
    !graphPlanarDecision (level13.getD 2031 dflt)) = true := by
  decide +kernel

theorem props13_2032 : (graphEndpointDecision (level13.getD 2032 dflt) && connCheck (level13.getD 2032 dflt) &&
    !graphPlanarDecision (level13.getD 2032 dflt)) = true := by
  decide +kernel

theorem props13_2033 : (graphEndpointDecision (level13.getD 2033 dflt) && connCheck (level13.getD 2033 dflt) &&
    !graphPlanarDecision (level13.getD 2033 dflt)) = true := by
  decide +kernel

theorem props13_2034 : (graphEndpointDecision (level13.getD 2034 dflt) && connCheck (level13.getD 2034 dflt) &&
    !graphPlanarDecision (level13.getD 2034 dflt)) = true := by
  decide +kernel

theorem props13_2035 : (graphEndpointDecision (level13.getD 2035 dflt) && connCheck (level13.getD 2035 dflt) &&
    !graphPlanarDecision (level13.getD 2035 dflt)) = true := by
  decide +kernel

theorem props13_2036 : (graphEndpointDecision (level13.getD 2036 dflt) && connCheck (level13.getD 2036 dflt) &&
    !graphPlanarDecision (level13.getD 2036 dflt)) = true := by
  decide +kernel

theorem props13_2037 : (graphEndpointDecision (level13.getD 2037 dflt) && connCheck (level13.getD 2037 dflt) &&
    !graphPlanarDecision (level13.getD 2037 dflt)) = true := by
  decide +kernel

theorem props13_2038 : (graphEndpointDecision (level13.getD 2038 dflt) && connCheck (level13.getD 2038 dflt) &&
    !graphPlanarDecision (level13.getD 2038 dflt)) = true := by
  decide +kernel

theorem props13_2039 : (graphEndpointDecision (level13.getD 2039 dflt) && connCheck (level13.getD 2039 dflt) &&
    !graphPlanarDecision (level13.getD 2039 dflt)) = true := by
  decide +kernel

theorem props13_chunk203 : ∀ i ∈ List.range' 2030 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 2030 ∨ i = 2031 ∨ i = 2032 ∨ i = 2033 ∨ i = 2034 ∨ i = 2035 ∨ i = 2036 ∨ i = 2037 ∨ i = 2038 ∨ i = 2039 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_2030, props13_2031, props13_2032, props13_2033, props13_2034, props13_2035, props13_2036, props13_2037, props13_2038, props13_2039]

end SymPlGH.Paper.Census
