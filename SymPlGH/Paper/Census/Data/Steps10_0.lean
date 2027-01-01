module

public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

def steps10_0 : List StepCert := [
  ⟨0, .loop 0, 5, [5, 2, 3, 4, 0, 1]⟩,
  ⟨0, .loop 1, 5, [2, 5, 0, 1, 3, 4]⟩,
  ⟨0, .loop 2, 5, [2, 0, 5, 1, 3, 4]⟩,
  ⟨0, .loop 3, 5, [2, 0, 1, 5, 3, 4]⟩,
  ⟨0, .loop 4, 5, [0, 2, 3, 4, 5, 1]⟩,
  ⟨0, .loop 5, 5, [0, 2, 3, 4, 1, 5]⟩,
  ⟨0, .pendant 0, 4, [6, 3, 4, 5, 1, 2, 0]⟩,
  ⟨0, .pendant 1, 4, [3, 6, 1, 2, 4, 5, 0]⟩,
  ⟨0, .pendant 2, 4, [3, 1, 6, 2, 4, 5, 0]⟩,
  ⟨0, .pendant 3, 4, [3, 1, 2, 6, 4, 5, 0]⟩,
  ⟨0, .pendant 4, 4, [1, 3, 4, 5, 6, 2, 0]⟩,
  ⟨0, .pendant 5, 4, [1, 3, 4, 5, 2, 6, 0]⟩,
  ⟨0, .parallel 0, 1, [4, 5, 0, 3, 1, 2]⟩,
  ⟨0, .parallel 1, 1, [4, 0, 5, 3, 1, 2]⟩,
  ⟨0, .parallel 2, 1, [4, 0, 3, 5, 1, 2]⟩,
  ⟨0, .parallel 3, 1, [0, 4, 1, 2, 5, 3]⟩,
  ⟨0, .parallel 4, 1, [0, 4, 1, 2, 3, 5]⟩,
  ⟨0, .parallel 5, 1, [0, 1, 4, 2, 5, 3]⟩,
  ⟨0, .parallel 6, 1, [0, 1, 4, 2, 3, 5]⟩,
  ⟨0, .parallel 7, 1, [0, 1, 2, 4, 5, 3]⟩,
  ⟨0, .parallel 8, 1, [0, 1, 2, 4, 3, 5]⟩,
  ⟨0, .subdivide 0, 3, [1, 2, 3, 4, 5, 6, 0]⟩,
  ⟨0, .subdivide 1, 3, [1, 3, 2, 4, 5, 6, 0]⟩,
  ⟨0, .subdivide 2, 3, [1, 3, 4, 2, 5, 6, 0]⟩,
  ⟨0, .subdivide 3, 3, [3, 1, 5, 6, 2, 4, 0]⟩,
  ⟨0, .subdivide 4, 3, [3, 1, 5, 6, 4, 2, 0]⟩,
  ⟨0, .subdivide 5, 3, [3, 5, 1, 6, 2, 4, 0]⟩,
  ⟨0, .subdivide 6, 3, [3, 5, 1, 6, 4, 2, 0]⟩,
  ⟨0, .subdivide 7, 3, [3, 5, 6, 1, 2, 4, 0]⟩,
  ⟨0, .subdivide 8, 3, [3, 5, 6, 1, 4, 2, 0]⟩]

theorem steps10_0_check : steps10_0.all (StepCert.check level9 level10) = true := by
  decide +kernel

end SymPlGH.Paper.Census
