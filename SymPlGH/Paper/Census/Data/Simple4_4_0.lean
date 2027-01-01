module

public import SymPlGH.Paper.Census.Data.SimpleLevels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

def simpleSteps4_4_0 : List SimpleStepCert := [
  ⟨0, 0, 1, 0, [0, 1, 2, 3]⟩,
  ⟨0, 0, 3, 1, [1, 0, 2, 3]⟩,
  ⟨0, 1, 2, 1, [0, 1, 3, 2]⟩,
  ⟨1, 0, 1, 1, [1, 2, 0, 3]⟩,
  ⟨1, 0, 2, 1, [1, 0, 2, 3]⟩,
  ⟨1, 1, 2, 1, [0, 1, 2, 3]⟩,
  ⟨2, 0, 1, 1, [0, 3, 1, 2]⟩,
  ⟨2, 0, 2, 1, [0, 1, 3, 2]⟩,
  ⟨2, 0, 3, 1, [0, 1, 2, 3]⟩]

theorem simpleSteps4_4_0_check : simpleSteps4_4_0.all (SimpleStepCert.check simple4_3 simple4_4) = true := by
  decide +kernel

end SymPlGH.Paper.Census
