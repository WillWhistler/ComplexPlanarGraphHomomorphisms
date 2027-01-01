module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_4300 : (graphEndpointDecision (level13.getD 4300 dflt) && connCheck (level13.getD 4300 dflt) &&
    !graphPlanarDecision (level13.getD 4300 dflt)) = true := by
  decide +kernel

theorem props13_4301 : (graphEndpointDecision (level13.getD 4301 dflt) && connCheck (level13.getD 4301 dflt) &&
    !graphPlanarDecision (level13.getD 4301 dflt)) = true := by
  decide +kernel

theorem props13_4302 : (graphEndpointDecision (level13.getD 4302 dflt) && connCheck (level13.getD 4302 dflt) &&
    !graphPlanarDecision (level13.getD 4302 dflt)) = true := by
  decide +kernel

theorem props13_4303 : (graphEndpointDecision (level13.getD 4303 dflt) && connCheck (level13.getD 4303 dflt) &&
    !graphPlanarDecision (level13.getD 4303 dflt)) = true := by
  decide +kernel

theorem props13_4304 : (graphEndpointDecision (level13.getD 4304 dflt) && connCheck (level13.getD 4304 dflt) &&
    !graphPlanarDecision (level13.getD 4304 dflt)) = true := by
  decide +kernel

theorem props13_4305 : (graphEndpointDecision (level13.getD 4305 dflt) && connCheck (level13.getD 4305 dflt) &&
    !graphPlanarDecision (level13.getD 4305 dflt)) = true := by
  decide +kernel

theorem props13_4306 : (graphEndpointDecision (level13.getD 4306 dflt) && connCheck (level13.getD 4306 dflt) &&
    !graphPlanarDecision (level13.getD 4306 dflt)) = true := by
  decide +kernel

theorem props13_4307 : (graphEndpointDecision (level13.getD 4307 dflt) && connCheck (level13.getD 4307 dflt) &&
    !graphPlanarDecision (level13.getD 4307 dflt)) = true := by
  decide +kernel

theorem props13_4308 : (graphEndpointDecision (level13.getD 4308 dflt) && connCheck (level13.getD 4308 dflt) &&
    !graphPlanarDecision (level13.getD 4308 dflt)) = true := by
  decide +kernel

theorem props13_4309 : (graphEndpointDecision (level13.getD 4309 dflt) && connCheck (level13.getD 4309 dflt) &&
    !graphPlanarDecision (level13.getD 4309 dflt)) = true := by
  decide +kernel

theorem props13_chunk430 : ∀ i ∈ List.range' 4300 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 4300 ∨ i = 4301 ∨ i = 4302 ∨ i = 4303 ∨ i = 4304 ∨ i = 4305 ∨ i = 4306 ∨ i = 4307 ∨ i = 4308 ∨ i = 4309 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_4300, props13_4301, props13_4302, props13_4303, props13_4304, props13_4305, props13_4306, props13_4307, props13_4308, props13_4309]

end SymPlGH.Paper.Census
