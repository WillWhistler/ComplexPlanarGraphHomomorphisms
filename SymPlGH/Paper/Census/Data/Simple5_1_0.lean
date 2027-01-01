module

public import SymPlGH.Paper.Census.Data.SimpleLevels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

def simpleSteps5_1_0 : List SimpleStepCert := [
  ⟨0, 0, 1, 0, [3, 4, 0, 1, 2]⟩,
  ⟨0, 0, 2, 0, [3, 0, 4, 1, 2]⟩,
  ⟨0, 0, 3, 0, [3, 0, 1, 4, 2]⟩,
  ⟨0, 0, 4, 0, [3, 0, 1, 2, 4]⟩,
  ⟨0, 1, 2, 0, [0, 3, 4, 1, 2]⟩,
  ⟨0, 1, 3, 0, [0, 3, 1, 4, 2]⟩,
  ⟨0, 1, 4, 0, [0, 3, 1, 2, 4]⟩,
  ⟨0, 2, 3, 0, [0, 1, 3, 4, 2]⟩,
  ⟨0, 2, 4, 0, [0, 1, 3, 2, 4]⟩,
  ⟨0, 3, 4, 0, [0, 1, 2, 3, 4]⟩]

theorem simpleSteps5_1_0_check : simpleSteps5_1_0.all (SimpleStepCert.check simple5_0 simple5_1) = true := by
  decide +kernel

end SymPlGH.Paper.Census
