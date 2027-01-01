module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_4030 : (graphEndpointDecision (level13.getD 4030 dflt) && connCheck (level13.getD 4030 dflt) &&
    !graphPlanarDecision (level13.getD 4030 dflt)) = true := by
  decide +kernel

theorem props13_4031 : (graphEndpointDecision (level13.getD 4031 dflt) && connCheck (level13.getD 4031 dflt) &&
    !graphPlanarDecision (level13.getD 4031 dflt)) = true := by
  decide +kernel

theorem props13_4032 : (graphEndpointDecision (level13.getD 4032 dflt) && connCheck (level13.getD 4032 dflt) &&
    !graphPlanarDecision (level13.getD 4032 dflt)) = true := by
  decide +kernel

theorem props13_4033 : (graphEndpointDecision (level13.getD 4033 dflt) && connCheck (level13.getD 4033 dflt) &&
    !graphPlanarDecision (level13.getD 4033 dflt)) = true := by
  decide +kernel

theorem props13_4034 : (graphEndpointDecision (level13.getD 4034 dflt) && connCheck (level13.getD 4034 dflt) &&
    !graphPlanarDecision (level13.getD 4034 dflt)) = true := by
  decide +kernel

theorem props13_4035 : (graphEndpointDecision (level13.getD 4035 dflt) && connCheck (level13.getD 4035 dflt) &&
    !graphPlanarDecision (level13.getD 4035 dflt)) = true := by
  decide +kernel

theorem props13_4036 : (graphEndpointDecision (level13.getD 4036 dflt) && connCheck (level13.getD 4036 dflt) &&
    !graphPlanarDecision (level13.getD 4036 dflt)) = true := by
  decide +kernel

theorem props13_4037 : (graphEndpointDecision (level13.getD 4037 dflt) && connCheck (level13.getD 4037 dflt) &&
    !graphPlanarDecision (level13.getD 4037 dflt)) = true := by
  decide +kernel

theorem props13_4038 : (graphEndpointDecision (level13.getD 4038 dflt) && connCheck (level13.getD 4038 dflt) &&
    !graphPlanarDecision (level13.getD 4038 dflt)) = true := by
  decide +kernel

theorem props13_4039 : (graphEndpointDecision (level13.getD 4039 dflt) && connCheck (level13.getD 4039 dflt) &&
    !graphPlanarDecision (level13.getD 4039 dflt)) = true := by
  decide +kernel

theorem props13_chunk403 : ∀ i ∈ List.range' 4030 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 4030 ∨ i = 4031 ∨ i = 4032 ∨ i = 4033 ∨ i = 4034 ∨ i = 4035 ∨ i = 4036 ∨ i = 4037 ∨ i = 4038 ∨ i = 4039 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_4030, props13_4031, props13_4032, props13_4033, props13_4034, props13_4035, props13_4036, props13_4037, props13_4038, props13_4039]

end SymPlGH.Paper.Census
