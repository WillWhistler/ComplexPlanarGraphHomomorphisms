module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_160 : (graphEndpointDecision (level13.getD 160 dflt) && connCheck (level13.getD 160 dflt) &&
    !graphPlanarDecision (level13.getD 160 dflt)) = true := by
  decide +kernel

theorem props13_161 : (graphEndpointDecision (level13.getD 161 dflt) && connCheck (level13.getD 161 dflt) &&
    !graphPlanarDecision (level13.getD 161 dflt)) = true := by
  decide +kernel

theorem props13_162 : (graphEndpointDecision (level13.getD 162 dflt) && connCheck (level13.getD 162 dflt) &&
    !graphPlanarDecision (level13.getD 162 dflt)) = true := by
  decide +kernel

theorem props13_163 : (graphEndpointDecision (level13.getD 163 dflt) && connCheck (level13.getD 163 dflt) &&
    !graphPlanarDecision (level13.getD 163 dflt)) = true := by
  decide +kernel

theorem props13_164 : (graphEndpointDecision (level13.getD 164 dflt) && connCheck (level13.getD 164 dflt) &&
    !graphPlanarDecision (level13.getD 164 dflt)) = true := by
  decide +kernel

theorem props13_165 : (graphEndpointDecision (level13.getD 165 dflt) && connCheck (level13.getD 165 dflt) &&
    !graphPlanarDecision (level13.getD 165 dflt)) = true := by
  decide +kernel

theorem props13_166 : (graphEndpointDecision (level13.getD 166 dflt) && connCheck (level13.getD 166 dflt) &&
    !graphPlanarDecision (level13.getD 166 dflt)) = true := by
  decide +kernel

theorem props13_167 : (graphEndpointDecision (level13.getD 167 dflt) && connCheck (level13.getD 167 dflt) &&
    !graphPlanarDecision (level13.getD 167 dflt)) = true := by
  decide +kernel

theorem props13_168 : (graphEndpointDecision (level13.getD 168 dflt) && connCheck (level13.getD 168 dflt) &&
    !graphPlanarDecision (level13.getD 168 dflt)) = true := by
  decide +kernel

theorem props13_169 : (graphEndpointDecision (level13.getD 169 dflt) && connCheck (level13.getD 169 dflt) &&
    !graphPlanarDecision (level13.getD 169 dflt)) = true := by
  decide +kernel

theorem props13_chunk16 : ∀ i ∈ List.range' 160 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 160 ∨ i = 161 ∨ i = 162 ∨ i = 163 ∨ i = 164 ∨ i = 165 ∨ i = 166 ∨ i = 167 ∨ i = 168 ∨ i = 169 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_160, props13_161, props13_162, props13_163, props13_164, props13_165, props13_166, props13_167, props13_168, props13_169]

end SymPlGH.Paper.Census
