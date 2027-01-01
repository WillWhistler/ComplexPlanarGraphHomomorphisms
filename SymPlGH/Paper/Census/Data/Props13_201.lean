module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_2010 : (graphEndpointDecision (level13.getD 2010 dflt) && connCheck (level13.getD 2010 dflt) &&
    !graphPlanarDecision (level13.getD 2010 dflt)) = true := by
  decide +kernel

theorem props13_2011 : (graphEndpointDecision (level13.getD 2011 dflt) && connCheck (level13.getD 2011 dflt) &&
    !graphPlanarDecision (level13.getD 2011 dflt)) = true := by
  decide +kernel

theorem props13_2012 : (graphEndpointDecision (level13.getD 2012 dflt) && connCheck (level13.getD 2012 dflt) &&
    !graphPlanarDecision (level13.getD 2012 dflt)) = true := by
  decide +kernel

theorem props13_2013 : (graphEndpointDecision (level13.getD 2013 dflt) && connCheck (level13.getD 2013 dflt) &&
    !graphPlanarDecision (level13.getD 2013 dflt)) = true := by
  decide +kernel

theorem props13_2014 : (graphEndpointDecision (level13.getD 2014 dflt) && connCheck (level13.getD 2014 dflt) &&
    !graphPlanarDecision (level13.getD 2014 dflt)) = true := by
  decide +kernel

theorem props13_2015 : (graphEndpointDecision (level13.getD 2015 dflt) && connCheck (level13.getD 2015 dflt) &&
    !graphPlanarDecision (level13.getD 2015 dflt)) = true := by
  decide +kernel

theorem props13_2016 : (graphEndpointDecision (level13.getD 2016 dflt) && connCheck (level13.getD 2016 dflt) &&
    !graphPlanarDecision (level13.getD 2016 dflt)) = true := by
  decide +kernel

theorem props13_2017 : (graphEndpointDecision (level13.getD 2017 dflt) && connCheck (level13.getD 2017 dflt) &&
    !graphPlanarDecision (level13.getD 2017 dflt)) = true := by
  decide +kernel

theorem props13_2018 : (graphEndpointDecision (level13.getD 2018 dflt) && connCheck (level13.getD 2018 dflt) &&
    !graphPlanarDecision (level13.getD 2018 dflt)) = true := by
  decide +kernel

theorem props13_2019 : (graphEndpointDecision (level13.getD 2019 dflt) && connCheck (level13.getD 2019 dflt) &&
    !graphPlanarDecision (level13.getD 2019 dflt)) = true := by
  decide +kernel

theorem props13_chunk201 : ∀ i ∈ List.range' 2010 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 2010 ∨ i = 2011 ∨ i = 2012 ∨ i = 2013 ∨ i = 2014 ∨ i = 2015 ∨ i = 2016 ∨ i = 2017 ∨ i = 2018 ∨ i = 2019 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_2010, props13_2011, props13_2012, props13_2013, props13_2014, props13_2015, props13_2016, props13_2017, props13_2018, props13_2019]

end SymPlGH.Paper.Census
