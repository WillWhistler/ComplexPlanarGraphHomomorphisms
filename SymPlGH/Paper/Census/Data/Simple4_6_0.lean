module

public import SymPlGH.Paper.Census.Data.SimpleLevels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

def simpleSteps4_6_0 : List SimpleStepCert := [
  ⟨0, 0, 1, 0, [0, 1, 2, 3]⟩]

theorem simpleSteps4_6_0_check : simpleSteps4_6_0.all (SimpleStepCert.check simple4_5 simple4_6) = true := by
  decide +kernel

end SymPlGH.Paper.Census
