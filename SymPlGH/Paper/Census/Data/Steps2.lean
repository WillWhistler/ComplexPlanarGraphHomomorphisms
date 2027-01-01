module

public import SymPlGH.Paper.Census.Data.Levels

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

/-- The step certificates into the level with 2 edge occurrences. -/
def steps2 : List StepCert :=
  []

theorem steps2_check : steps2.all (StepCert.check level1 level2) = true := by
  rfl

/-- Every operation on every representative of the previous level has a certificate. -/
theorem steps2_cover : steps2.map (fun c => (c.src, c.op)) =
    (List.range level1.length).flatMap (fun s => (opsOf (level1.getD s ⟨0, []⟩)).map (s, ·)) := by
  decide +kernel

end SymPlGH.Paper.Census
