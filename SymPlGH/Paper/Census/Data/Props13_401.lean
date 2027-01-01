module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_4010 : (graphEndpointDecision (level13.getD 4010 dflt) && connCheck (level13.getD 4010 dflt) &&
    !graphPlanarDecision (level13.getD 4010 dflt)) = true := by
  decide +kernel

theorem props13_4011 : (graphEndpointDecision (level13.getD 4011 dflt) && connCheck (level13.getD 4011 dflt) &&
    !graphPlanarDecision (level13.getD 4011 dflt)) = true := by
  decide +kernel

theorem props13_4012 : (graphEndpointDecision (level13.getD 4012 dflt) && connCheck (level13.getD 4012 dflt) &&
    !graphPlanarDecision (level13.getD 4012 dflt)) = true := by
  decide +kernel

theorem props13_4013 : (graphEndpointDecision (level13.getD 4013 dflt) && connCheck (level13.getD 4013 dflt) &&
    !graphPlanarDecision (level13.getD 4013 dflt)) = true := by
  decide +kernel

theorem props13_4014 : (graphEndpointDecision (level13.getD 4014 dflt) && connCheck (level13.getD 4014 dflt) &&
    !graphPlanarDecision (level13.getD 4014 dflt)) = true := by
  decide +kernel

theorem props13_4015 : (graphEndpointDecision (level13.getD 4015 dflt) && connCheck (level13.getD 4015 dflt) &&
    !graphPlanarDecision (level13.getD 4015 dflt)) = true := by
  decide +kernel

theorem props13_4016 : (graphEndpointDecision (level13.getD 4016 dflt) && connCheck (level13.getD 4016 dflt) &&
    !graphPlanarDecision (level13.getD 4016 dflt)) = true := by
  decide +kernel

theorem props13_4017 : (graphEndpointDecision (level13.getD 4017 dflt) && connCheck (level13.getD 4017 dflt) &&
    !graphPlanarDecision (level13.getD 4017 dflt)) = true := by
  decide +kernel

theorem props13_4018 : (graphEndpointDecision (level13.getD 4018 dflt) && connCheck (level13.getD 4018 dflt) &&
    !graphPlanarDecision (level13.getD 4018 dflt)) = true := by
  decide +kernel

theorem props13_4019 : (graphEndpointDecision (level13.getD 4019 dflt) && connCheck (level13.getD 4019 dflt) &&
    !graphPlanarDecision (level13.getD 4019 dflt)) = true := by
  decide +kernel

theorem props13_chunk401 : ∀ i ∈ List.range' 4010 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 4010 ∨ i = 4011 ∨ i = 4012 ∨ i = 4013 ∨ i = 4014 ∨ i = 4015 ∨ i = 4016 ∨ i = 4017 ∨ i = 4018 ∨ i = 4019 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_4010, props13_4011, props13_4012, props13_4013, props13_4014, props13_4015, props13_4016, props13_4017, props13_4018, props13_4019]

end SymPlGH.Paper.Census
