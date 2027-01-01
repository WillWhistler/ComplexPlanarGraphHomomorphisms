module

public import SymPlGH.Paper.Census.Data.SimpleLevels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

def simpleSteps5_7_0 : List SimpleStepCert := [
  ⟨0, 0, 2, 0, [1, 0, 3, 4, 2]⟩,
  ⟨0, 0, 4, 1, [2, 0, 1, 3, 4]⟩,
  ⟨0, 1, 2, 0, [0, 1, 3, 2, 4]⟩,
  ⟨0, 1, 3, 1, [0, 2, 1, 4, 3]⟩,
  ⟨1, 0, 1, 0, [3, 4, 0, 1, 2]⟩,
  ⟨1, 0, 2, 0, [3, 0, 4, 1, 2]⟩,
  ⟨1, 1, 2, 0, [0, 3, 4, 1, 2]⟩,
  ⟨1, 3, 4, 2, [0, 1, 2, 3, 4]⟩,
  ⟨2, 0, 1, 1, [0, 2, 1, 3, 4]⟩,
  ⟨2, 0, 2, 1, [0, 1, 2, 3, 4]⟩,
  ⟨2, 0, 3, 2, [0, 1, 2, 3, 4]⟩,
  ⟨2, 1, 2, 3, [0, 1, 2, 3, 4]⟩,
  ⟨3, 0, 1, 0, [0, 1, 2, 3, 4]⟩,
  ⟨3, 0, 3, 1, [0, 1, 2, 4, 3]⟩,
  ⟨3, 0, 4, 1, [0, 1, 2, 3, 4]⟩,
  ⟨3, 1, 2, 3, [0, 1, 4, 2, 3]⟩,
  ⟨4, 0, 2, 1, [2, 0, 3, 1, 4]⟩,
  ⟨4, 0, 3, 1, [2, 0, 1, 3, 4]⟩,
  ⟨4, 1, 2, 1, [0, 2, 3, 1, 4]⟩,
  ⟨4, 1, 3, 1, [0, 2, 1, 3, 4]⟩,
  ⟨5, 0, 1, 3, [0, 4, 1, 2, 3]⟩,
  ⟨5, 0, 2, 3, [0, 1, 4, 2, 3]⟩,
  ⟨5, 0, 3, 3, [0, 1, 2, 4, 3]⟩,
  ⟨5, 0, 4, 3, [0, 1, 2, 3, 4]⟩]

theorem simpleSteps5_7_0_check : simpleSteps5_7_0.all (SimpleStepCert.check simple5_6 simple5_7) = true := by
  decide +kernel

end SymPlGH.Paper.Census
