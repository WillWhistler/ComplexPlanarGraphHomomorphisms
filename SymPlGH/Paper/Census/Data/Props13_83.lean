module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_830 : (graphEndpointDecision (level13.getD 830 dflt) && connCheck (level13.getD 830 dflt) &&
    !graphPlanarDecision (level13.getD 830 dflt)) = true := by
  decide +kernel

theorem props13_831 : (graphEndpointDecision (level13.getD 831 dflt) && connCheck (level13.getD 831 dflt) &&
    !graphPlanarDecision (level13.getD 831 dflt)) = true := by
  decide +kernel

theorem props13_832 : (graphEndpointDecision (level13.getD 832 dflt) && connCheck (level13.getD 832 dflt) &&
    !graphPlanarDecision (level13.getD 832 dflt)) = true := by
  decide +kernel

theorem props13_833 : (graphEndpointDecision (level13.getD 833 dflt) && connCheck (level13.getD 833 dflt) &&
    !graphPlanarDecision (level13.getD 833 dflt)) = true := by
  decide +kernel

theorem props13_834 : (graphEndpointDecision (level13.getD 834 dflt) && connCheck (level13.getD 834 dflt) &&
    !graphPlanarDecision (level13.getD 834 dflt)) = true := by
  decide +kernel

theorem props13_835 : (graphEndpointDecision (level13.getD 835 dflt) && connCheck (level13.getD 835 dflt) &&
    !graphPlanarDecision (level13.getD 835 dflt)) = true := by
  decide +kernel

theorem props13_836 : (graphEndpointDecision (level13.getD 836 dflt) && connCheck (level13.getD 836 dflt) &&
    !graphPlanarDecision (level13.getD 836 dflt)) = true := by
  decide +kernel

theorem props13_837 : (graphEndpointDecision (level13.getD 837 dflt) && connCheck (level13.getD 837 dflt) &&
    !graphPlanarDecision (level13.getD 837 dflt)) = true := by
  decide +kernel

theorem props13_838 : (graphEndpointDecision (level13.getD 838 dflt) && connCheck (level13.getD 838 dflt) &&
    !graphPlanarDecision (level13.getD 838 dflt)) = true := by
  decide +kernel

theorem props13_839 : (graphEndpointDecision (level13.getD 839 dflt) && connCheck (level13.getD 839 dflt) &&
    !graphPlanarDecision (level13.getD 839 dflt)) = true := by
  decide +kernel

theorem props13_chunk83 : ∀ i ∈ List.range' 830 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 830 ∨ i = 831 ∨ i = 832 ∨ i = 833 ∨ i = 834 ∨ i = 835 ∨ i = 836 ∨ i = 837 ∨ i = 838 ∨ i = 839 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_830, props13_831, props13_832, props13_833, props13_834, props13_835, props13_836, props13_837, props13_838, props13_839]

end SymPlGH.Paper.Census
