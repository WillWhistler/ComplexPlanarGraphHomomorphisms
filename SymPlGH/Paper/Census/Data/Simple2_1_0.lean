module

public import SymPlGH.Paper.Census.Data.SimpleLevels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

def simpleSteps2_1_0 : List SimpleStepCert := [
  ⟨0, 0, 1, 0, [0, 1]⟩]

theorem simpleSteps2_1_0_check : simpleSteps2_1_0.all (SimpleStepCert.check simple2_0 simple2_1) = true := by
  decide +kernel

end SymPlGH.Paper.Census
