module

public import SymPlGH.Paper.Census.Data.SimpleLevels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

def simpleSteps6_1_0 : List SimpleStepCert := [
  ⟨0, 0, 1, 0, [4, 5, 0, 1, 2, 3]⟩,
  ⟨0, 0, 2, 0, [4, 0, 5, 1, 2, 3]⟩,
  ⟨0, 0, 3, 0, [4, 0, 1, 5, 2, 3]⟩,
  ⟨0, 0, 4, 0, [4, 0, 1, 2, 5, 3]⟩,
  ⟨0, 0, 5, 0, [4, 0, 1, 2, 3, 5]⟩,
  ⟨0, 1, 2, 0, [0, 4, 5, 1, 2, 3]⟩,
  ⟨0, 1, 3, 0, [0, 4, 1, 5, 2, 3]⟩,
  ⟨0, 1, 4, 0, [0, 4, 1, 2, 5, 3]⟩,
  ⟨0, 1, 5, 0, [0, 4, 1, 2, 3, 5]⟩,
  ⟨0, 2, 3, 0, [0, 1, 4, 5, 2, 3]⟩,
  ⟨0, 2, 4, 0, [0, 1, 4, 2, 5, 3]⟩,
  ⟨0, 2, 5, 0, [0, 1, 4, 2, 3, 5]⟩,
  ⟨0, 3, 4, 0, [0, 1, 2, 4, 5, 3]⟩,
  ⟨0, 3, 5, 0, [0, 1, 2, 4, 3, 5]⟩,
  ⟨0, 4, 5, 0, [0, 1, 2, 3, 4, 5]⟩]

theorem simpleSteps6_1_0_check : simpleSteps6_1_0.all (SimpleStepCert.check simple6_0 simple6_1) = true := by
  decide +kernel

end SymPlGH.Paper.Census
