module

public import SymPlGH.Paper.Census.Data.SimpleLevels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

def simpleSteps7_2_0 : List SimpleStepCert := [
  ⟨0, 0, 1, 0, [3, 4, 0, 1, 2, 5, 6]⟩,
  ⟨0, 0, 2, 0, [3, 0, 4, 1, 2, 5, 6]⟩,
  ⟨0, 0, 3, 0, [3, 0, 1, 4, 2, 5, 6]⟩,
  ⟨0, 0, 4, 0, [3, 0, 1, 2, 4, 5, 6]⟩,
  ⟨0, 0, 5, 1, [4, 0, 1, 2, 3, 6, 5]⟩,
  ⟨0, 0, 6, 1, [4, 0, 1, 2, 3, 5, 6]⟩,
  ⟨0, 1, 2, 0, [0, 3, 4, 1, 2, 5, 6]⟩,
  ⟨0, 1, 3, 0, [0, 3, 1, 4, 2, 5, 6]⟩,
  ⟨0, 1, 4, 0, [0, 3, 1, 2, 4, 5, 6]⟩,
  ⟨0, 1, 5, 1, [0, 4, 1, 2, 3, 6, 5]⟩,
  ⟨0, 1, 6, 1, [0, 4, 1, 2, 3, 5, 6]⟩,
  ⟨0, 2, 3, 0, [0, 1, 3, 4, 2, 5, 6]⟩,
  ⟨0, 2, 4, 0, [0, 1, 3, 2, 4, 5, 6]⟩,
  ⟨0, 2, 5, 1, [0, 1, 4, 2, 3, 6, 5]⟩,
  ⟨0, 2, 6, 1, [0, 1, 4, 2, 3, 5, 6]⟩,
  ⟨0, 3, 4, 0, [0, 1, 2, 3, 4, 5, 6]⟩,
  ⟨0, 3, 5, 1, [0, 1, 2, 4, 3, 6, 5]⟩,
  ⟨0, 3, 6, 1, [0, 1, 2, 4, 3, 5, 6]⟩,
  ⟨0, 4, 5, 1, [0, 1, 2, 3, 4, 6, 5]⟩,
  ⟨0, 4, 6, 1, [0, 1, 2, 3, 4, 5, 6]⟩]

theorem simpleSteps7_2_0_check : simpleSteps7_2_0.all (SimpleStepCert.check simple7_1 simple7_2) = true := by
  decide +kernel

end SymPlGH.Paper.Census
