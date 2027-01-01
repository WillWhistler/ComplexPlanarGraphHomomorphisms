module

public import SymPlGH.Paper.Census.Data.SimpleLevels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

def simpleSteps7_9_5 : List SimpleStepCert := [
  ⟨96, 0, 3, 121, [1, 0, 2, 4, 3, 5, 6]⟩,
  ⟨96, 0, 4, 121, [1, 0, 2, 3, 4, 5, 6]⟩,
  ⟨96, 0, 5, 122, [1, 0, 2, 3, 4, 6, 5]⟩,
  ⟨96, 0, 6, 122, [1, 0, 2, 3, 4, 5, 6]⟩,
  ⟨96, 1, 2, 120, [0, 1, 2, 3, 4, 5, 6]⟩,
  ⟨96, 1, 3, 121, [0, 1, 2, 4, 3, 5, 6]⟩,
  ⟨96, 1, 4, 121, [0, 1, 2, 3, 4, 5, 6]⟩,
  ⟨96, 1, 5, 122, [0, 1, 2, 3, 4, 6, 5]⟩,
  ⟨96, 1, 6, 122, [0, 1, 2, 3, 4, 5, 6]⟩,
  ⟨96, 2, 3, 130, [0, 1, 2, 4, 3, 5, 6]⟩,
  ⟨96, 2, 4, 130, [0, 1, 2, 3, 4, 5, 6]⟩]

theorem simpleSteps7_9_5_check : simpleSteps7_9_5.all (SimpleStepCert.check simple7_8 simple7_9) = true := by
  decide +kernel

end SymPlGH.Paper.Census
