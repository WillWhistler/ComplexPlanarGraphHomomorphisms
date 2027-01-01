module

public import SymPlGH.Paper.Census.Data.SimpleLevels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

def simpleSteps4_1_0 : List SimpleStepCert := [
  ⟨0, 0, 1, 0, [2, 3, 0, 1]⟩,
  ⟨0, 0, 2, 0, [2, 0, 3, 1]⟩,
  ⟨0, 0, 3, 0, [2, 0, 1, 3]⟩,
  ⟨0, 1, 2, 0, [0, 2, 3, 1]⟩,
  ⟨0, 1, 3, 0, [0, 2, 1, 3]⟩,
  ⟨0, 2, 3, 0, [0, 1, 2, 3]⟩]

theorem simpleSteps4_1_0_check : simpleSteps4_1_0.all (SimpleStepCert.check simple4_0 simple4_1) = true := by
  decide +kernel

end SymPlGH.Paper.Census
