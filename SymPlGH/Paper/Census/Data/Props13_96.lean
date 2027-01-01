module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_960 : (graphEndpointDecision (level13.getD 960 dflt) && connCheck (level13.getD 960 dflt) &&
    !graphPlanarDecision (level13.getD 960 dflt)) = true := by
  decide +kernel

theorem props13_961 : (graphEndpointDecision (level13.getD 961 dflt) && connCheck (level13.getD 961 dflt) &&
    !graphPlanarDecision (level13.getD 961 dflt)) = true := by
  decide +kernel

theorem props13_962 : (graphEndpointDecision (level13.getD 962 dflt) && connCheck (level13.getD 962 dflt) &&
    !graphPlanarDecision (level13.getD 962 dflt)) = true := by
  decide +kernel

theorem props13_963 : (graphEndpointDecision (level13.getD 963 dflt) && connCheck (level13.getD 963 dflt) &&
    !graphPlanarDecision (level13.getD 963 dflt)) = true := by
  decide +kernel

theorem props13_964 : (graphEndpointDecision (level13.getD 964 dflt) && connCheck (level13.getD 964 dflt) &&
    !graphPlanarDecision (level13.getD 964 dflt)) = true := by
  decide +kernel

theorem props13_965 : (graphEndpointDecision (level13.getD 965 dflt) && connCheck (level13.getD 965 dflt) &&
    !graphPlanarDecision (level13.getD 965 dflt)) = true := by
  decide +kernel

theorem props13_966 : (graphEndpointDecision (level13.getD 966 dflt) && connCheck (level13.getD 966 dflt) &&
    !graphPlanarDecision (level13.getD 966 dflt)) = true := by
  decide +kernel

theorem props13_967 : (graphEndpointDecision (level13.getD 967 dflt) && connCheck (level13.getD 967 dflt) &&
    !graphPlanarDecision (level13.getD 967 dflt)) = true := by
  decide +kernel

theorem props13_968 : (graphEndpointDecision (level13.getD 968 dflt) && connCheck (level13.getD 968 dflt) &&
    !graphPlanarDecision (level13.getD 968 dflt)) = true := by
  decide +kernel

theorem props13_969 : (graphEndpointDecision (level13.getD 969 dflt) && connCheck (level13.getD 969 dflt) &&
    !graphPlanarDecision (level13.getD 969 dflt)) = true := by
  decide +kernel

theorem props13_chunk96 : ∀ i ∈ List.range' 960 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 960 ∨ i = 961 ∨ i = 962 ∨ i = 963 ∨ i = 964 ∨ i = 965 ∨ i = 966 ∨ i = 967 ∨ i = 968 ∨ i = 969 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_960, props13_961, props13_962, props13_963, props13_964, props13_965, props13_966, props13_967, props13_968, props13_969]

end SymPlGH.Paper.Census
