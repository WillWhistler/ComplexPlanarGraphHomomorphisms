module

public import SymPlGH.Paper.Census.Data.SimpleLevels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

def simpleSteps4_3_0 : List SimpleStepCert := [
  ⟨0, 0, 2, 0, [2, 0, 3, 1]⟩,
  ⟨0, 0, 3, 0, [2, 0, 1, 3]⟩,
  ⟨0, 1, 2, 0, [0, 2, 3, 1]⟩,
  ⟨0, 1, 3, 0, [0, 2, 1, 3]⟩,
  ⟨1, 0, 1, 0, [0, 2, 1, 3]⟩,
  ⟨1, 0, 2, 0, [0, 1, 2, 3]⟩,
  ⟨1, 0, 3, 1, [0, 1, 2, 3]⟩,
  ⟨1, 1, 2, 2, [0, 1, 2, 3]⟩]

theorem simpleSteps4_3_0_check : simpleSteps4_3_0.all (SimpleStepCert.check simple4_2 simple4_3) = true := by
  decide +kernel

end SymPlGH.Paper.Census
