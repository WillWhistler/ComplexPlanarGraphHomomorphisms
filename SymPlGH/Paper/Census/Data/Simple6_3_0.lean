module

public import SymPlGH.Paper.Census.Data.SimpleLevels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

def simpleSteps6_3_0 : List SimpleStepCert := [
  ⟨0, 0, 1, 0, [0, 1, 2, 3, 4, 5]⟩,
  ⟨0, 0, 2, 1, [3, 0, 5, 4, 1, 2]⟩,
  ⟨0, 0, 3, 1, [3, 0, 4, 5, 1, 2]⟩,
  ⟨0, 0, 4, 1, [3, 0, 1, 2, 5, 4]⟩,
  ⟨0, 0, 5, 1, [3, 0, 1, 2, 4, 5]⟩,
  ⟨0, 1, 2, 1, [0, 3, 5, 4, 1, 2]⟩,
  ⟨0, 1, 3, 1, [0, 3, 4, 5, 1, 2]⟩,
  ⟨0, 1, 4, 1, [0, 3, 1, 2, 5, 4]⟩,
  ⟨0, 1, 5, 1, [0, 3, 1, 2, 4, 5]⟩,
  ⟨0, 2, 4, 2, [0, 1, 4, 2, 5, 3]⟩,
  ⟨0, 2, 5, 2, [0, 1, 4, 2, 3, 5]⟩,
  ⟨0, 3, 4, 2, [0, 1, 2, 4, 5, 3]⟩,
  ⟨0, 3, 5, 2, [0, 1, 2, 4, 3, 5]⟩,
  ⟨1, 0, 1, 1, [1, 2, 0, 3, 4, 5]⟩,
  ⟨1, 0, 2, 1, [1, 0, 2, 3, 4, 5]⟩,
  ⟨1, 0, 3, 2, [2, 0, 1, 4, 3, 5]⟩,
  ⟨1, 0, 4, 2, [2, 0, 1, 3, 4, 5]⟩,
  ⟨1, 0, 5, 3, [2, 0, 1, 3, 4, 5]⟩,
  ⟨1, 1, 2, 1, [0, 1, 2, 3, 4, 5]⟩,
  ⟨1, 1, 3, 2, [0, 2, 1, 4, 3, 5]⟩,
  ⟨1, 1, 4, 2, [0, 2, 1, 3, 4, 5]⟩,
  ⟨1, 1, 5, 3, [0, 2, 1, 3, 4, 5]⟩,
  ⟨1, 2, 3, 2, [0, 1, 2, 4, 3, 5]⟩,
  ⟨1, 2, 4, 2, [0, 1, 2, 3, 4, 5]⟩,
  ⟨1, 2, 5, 3, [0, 1, 2, 3, 4, 5]⟩,
  ⟨1, 3, 4, 4, [0, 1, 2, 3, 4, 5]⟩]

theorem simpleSteps6_3_0_check : simpleSteps6_3_0.all (SimpleStepCert.check simple6_2 simple6_3) = true := by
  decide +kernel

end SymPlGH.Paper.Census
