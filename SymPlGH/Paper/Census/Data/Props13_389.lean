module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_3890 : (graphEndpointDecision (level13.getD 3890 dflt) && connCheck (level13.getD 3890 dflt) &&
    !graphPlanarDecision (level13.getD 3890 dflt)) = true := by
  decide +kernel

theorem props13_3891 : (graphEndpointDecision (level13.getD 3891 dflt) && connCheck (level13.getD 3891 dflt) &&
    !graphPlanarDecision (level13.getD 3891 dflt)) = true := by
  decide +kernel

theorem props13_3892 : (graphEndpointDecision (level13.getD 3892 dflt) && connCheck (level13.getD 3892 dflt) &&
    !graphPlanarDecision (level13.getD 3892 dflt)) = true := by
  decide +kernel

theorem props13_3893 : (graphEndpointDecision (level13.getD 3893 dflt) && connCheck (level13.getD 3893 dflt) &&
    !graphPlanarDecision (level13.getD 3893 dflt)) = true := by
  decide +kernel

theorem props13_3894 : (graphEndpointDecision (level13.getD 3894 dflt) && connCheck (level13.getD 3894 dflt) &&
    !graphPlanarDecision (level13.getD 3894 dflt)) = true := by
  decide +kernel

theorem props13_3895 : (graphEndpointDecision (level13.getD 3895 dflt) && connCheck (level13.getD 3895 dflt) &&
    !graphPlanarDecision (level13.getD 3895 dflt)) = true := by
  decide +kernel

theorem props13_3896 : (graphEndpointDecision (level13.getD 3896 dflt) && connCheck (level13.getD 3896 dflt) &&
    !graphPlanarDecision (level13.getD 3896 dflt)) = true := by
  decide +kernel

theorem props13_3897 : (graphEndpointDecision (level13.getD 3897 dflt) && connCheck (level13.getD 3897 dflt) &&
    !graphPlanarDecision (level13.getD 3897 dflt)) = true := by
  decide +kernel

theorem props13_3898 : (graphEndpointDecision (level13.getD 3898 dflt) && connCheck (level13.getD 3898 dflt) &&
    !graphPlanarDecision (level13.getD 3898 dflt)) = true := by
  decide +kernel

theorem props13_3899 : (graphEndpointDecision (level13.getD 3899 dflt) && connCheck (level13.getD 3899 dflt) &&
    !graphPlanarDecision (level13.getD 3899 dflt)) = true := by
  decide +kernel

theorem props13_chunk389 : ∀ i ∈ List.range' 3890 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 3890 ∨ i = 3891 ∨ i = 3892 ∨ i = 3893 ∨ i = 3894 ∨ i = 3895 ∨ i = 3896 ∨ i = 3897 ∨ i = 3898 ∨ i = 3899 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_3890, props13_3891, props13_3892, props13_3893, props13_3894, props13_3895, props13_3896, props13_3897, props13_3898, props13_3899]

end SymPlGH.Paper.Census
