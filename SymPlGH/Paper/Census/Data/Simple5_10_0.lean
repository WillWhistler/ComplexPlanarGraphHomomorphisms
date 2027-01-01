module

public import SymPlGH.Paper.Census.Data.SimpleLevels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

def simpleSteps5_10_0 : List SimpleStepCert := [
  ⟨0, 0, 1, 0, [0, 1, 2, 3, 4]⟩]

theorem simpleSteps5_10_0_check : simpleSteps5_10_0.all (SimpleStepCert.check simple5_9 simple5_10) = true := by
  decide +kernel

end SymPlGH.Paper.Census
