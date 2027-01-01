module

public import SymPlGH.Paper.Census.Data.Steps10_0

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

/-- The step certificates into the level with 10 edge occurrences. -/
def steps10 : List StepCert :=
  steps10_0

theorem steps10_check : steps10.all (StepCert.check level9 level10) = true := by
  simp only [steps10, List.all_append, steps10_0_check, Bool.and_self]

/-- Every operation on every representative of the previous level has a certificate. -/
theorem steps10_cover : steps10.map (fun c => (c.src, c.op)) =
    (List.range level9.length).flatMap (fun s => (opsOf (level9.getD s ⟨0, []⟩)).map (s, ·)) := by
  decide +kernel

end SymPlGH.Paper.Census
