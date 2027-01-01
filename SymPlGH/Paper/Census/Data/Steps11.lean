module

public import SymPlGH.Paper.Census.Data.Steps11_0

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

/-- The step certificates into the level with 11 edge occurrences. -/
def steps11 : List StepCert :=
  steps11_0

theorem steps11_check : steps11.all (StepCert.check level10 level11) = true := by
  simp only [steps11, List.all_append, steps11_0_check, Bool.and_self]

/-- Every operation on every representative of the previous level has a certificate. -/
theorem steps11_cover : steps11.map (fun c => (c.src, c.op)) =
    (List.range level10.length).flatMap (fun s => (opsOf (level10.getD s ⟨0, []⟩)).map (s, ·)) := by
  decide +kernel

end SymPlGH.Paper.Census
