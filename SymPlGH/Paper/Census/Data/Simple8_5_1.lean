module

public import SymPlGH.Paper.Census.Data.SimpleLevels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

def simpleSteps8_5_1 : List SimpleStepCert := [
  ⟨10, 1, 5, 16, [0, 2, 1, 3, 4, 6, 5, 7]⟩,
  ⟨10, 1, 6, 16, [0, 2, 1, 3, 4, 5, 6, 7]⟩,
  ⟨10, 1, 7, 23, [0, 2, 1, 3, 4, 5, 6, 7]⟩,
  ⟨10, 2, 3, 16, [0, 1, 2, 6, 3, 4, 5, 7]⟩,
  ⟨10, 2, 4, 16, [0, 1, 2, 3, 6, 4, 5, 7]⟩,
  ⟨10, 2, 5, 16, [0, 1, 2, 3, 4, 6, 5, 7]⟩,
  ⟨10, 2, 6, 16, [0, 1, 2, 3, 4, 5, 6, 7]⟩,
  ⟨10, 2, 7, 23, [0, 1, 2, 3, 4, 5, 6, 7]⟩,
  ⟨10, 3, 4, 21, [0, 1, 2, 5, 6, 3, 4, 7]⟩,
  ⟨10, 3, 5, 21, [0, 1, 2, 5, 3, 6, 4, 7]⟩,
  ⟨10, 3, 6, 21, [0, 1, 2, 5, 3, 4, 6, 7]⟩,
  ⟨10, 4, 5, 21, [0, 1, 2, 3, 5, 6, 4, 7]⟩,
  ⟨10, 4, 6, 21, [0, 1, 2, 3, 5, 4, 6, 7]⟩,
  ⟨10, 5, 6, 21, [0, 1, 2, 3, 4, 5, 6, 7]⟩]

theorem simpleSteps8_5_1_check : simpleSteps8_5_1.all (SimpleStepCert.check simple8_4 simple8_5) = true := by
  decide +kernel

end SymPlGH.Paper.Census
