module

public import SymPlGH.Paper.Census.Data.Levels

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

/-- The step certificates into the level with 3 edge occurrences. -/
def steps3 : List StepCert :=
  []

theorem steps3_check : steps3.all (StepCert.check level2 level3) = true := by
  rfl

/-- Every operation on every representative of the previous level has a certificate. -/
theorem steps3_cover : steps3.map (fun c => (c.src, c.op)) =
    (List.range level2.length).flatMap (fun s => (opsOf (level2.getD s ⟨0, []⟩)).map (s, ·)) := by
  decide +kernel

end SymPlGH.Paper.Census
