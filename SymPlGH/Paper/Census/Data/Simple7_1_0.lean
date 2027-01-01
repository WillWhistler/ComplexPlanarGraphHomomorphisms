module

public import SymPlGH.Paper.Census.Data.SimpleLevels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

def simpleSteps7_1_0 : List SimpleStepCert := [
  ⟨0, 0, 1, 0, [5, 6, 0, 1, 2, 3, 4]⟩,
  ⟨0, 0, 2, 0, [5, 0, 6, 1, 2, 3, 4]⟩,
  ⟨0, 0, 3, 0, [5, 0, 1, 6, 2, 3, 4]⟩,
  ⟨0, 0, 4, 0, [5, 0, 1, 2, 6, 3, 4]⟩,
  ⟨0, 0, 5, 0, [5, 0, 1, 2, 3, 6, 4]⟩,
  ⟨0, 0, 6, 0, [5, 0, 1, 2, 3, 4, 6]⟩,
  ⟨0, 1, 2, 0, [0, 5, 6, 1, 2, 3, 4]⟩,
  ⟨0, 1, 3, 0, [0, 5, 1, 6, 2, 3, 4]⟩,
  ⟨0, 1, 4, 0, [0, 5, 1, 2, 6, 3, 4]⟩,
  ⟨0, 1, 5, 0, [0, 5, 1, 2, 3, 6, 4]⟩,
  ⟨0, 1, 6, 0, [0, 5, 1, 2, 3, 4, 6]⟩,
  ⟨0, 2, 3, 0, [0, 1, 5, 6, 2, 3, 4]⟩,
  ⟨0, 2, 4, 0, [0, 1, 5, 2, 6, 3, 4]⟩,
  ⟨0, 2, 5, 0, [0, 1, 5, 2, 3, 6, 4]⟩,
  ⟨0, 2, 6, 0, [0, 1, 5, 2, 3, 4, 6]⟩,
  ⟨0, 3, 4, 0, [0, 1, 2, 5, 6, 3, 4]⟩,
  ⟨0, 3, 5, 0, [0, 1, 2, 5, 3, 6, 4]⟩,
  ⟨0, 3, 6, 0, [0, 1, 2, 5, 3, 4, 6]⟩,
  ⟨0, 4, 5, 0, [0, 1, 2, 3, 5, 6, 4]⟩,
  ⟨0, 4, 6, 0, [0, 1, 2, 3, 5, 4, 6]⟩,
  ⟨0, 5, 6, 0, [0, 1, 2, 3, 4, 5, 6]⟩]

theorem simpleSteps7_1_0_check : simpleSteps7_1_0.all (SimpleStepCert.check simple7_0 simple7_1) = true := by
  decide +kernel

end SymPlGH.Paper.Census
