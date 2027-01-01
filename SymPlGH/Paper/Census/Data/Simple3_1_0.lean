module

public import SymPlGH.Paper.Census.Data.SimpleLevels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

def simpleSteps3_1_0 : List SimpleStepCert := [
  ⟨0, 0, 1, 0, [1, 2, 0]⟩,
  ⟨0, 0, 2, 0, [1, 0, 2]⟩,
  ⟨0, 1, 2, 0, [0, 1, 2]⟩]

theorem simpleSteps3_1_0_check : simpleSteps3_1_0.all (SimpleStepCert.check simple3_0 simple3_1) = true := by
  decide +kernel

end SymPlGH.Paper.Census
