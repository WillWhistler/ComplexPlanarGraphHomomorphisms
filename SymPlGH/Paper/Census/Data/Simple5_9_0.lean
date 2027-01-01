module

public import SymPlGH.Paper.Census.Data.SimpleLevels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

def simpleSteps5_9_0 : List SimpleStepCert := [
  ⟨0, 0, 3, 0, [2, 0, 1, 3, 4]⟩,
  ⟨0, 1, 2, 0, [0, 2, 3, 1, 4]⟩,
  ⟨1, 0, 1, 0, [0, 2, 1, 3, 4]⟩,
  ⟨1, 0, 2, 0, [0, 1, 2, 3, 4]⟩]

theorem simpleSteps5_9_0_check : simpleSteps5_9_0.all (SimpleStepCert.check simple5_8 simple5_9) = true := by
  decide +kernel

end SymPlGH.Paper.Census
