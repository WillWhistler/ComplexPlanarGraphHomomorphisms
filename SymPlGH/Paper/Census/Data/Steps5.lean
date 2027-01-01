module

public import SymPlGH.Paper.Census.Data.Levels

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

/-- The step certificates into the level with 5 edge occurrences. -/
def steps5 : List StepCert :=
  []

theorem steps5_check : steps5.all (StepCert.check level4 level5) = true := by
  rfl

/-- Every operation on every representative of the previous level has a certificate. -/
theorem steps5_cover : steps5.map (fun c => (c.src, c.op)) =
    (List.range level4.length).flatMap (fun s => (opsOf (level4.getD s ⟨0, []⟩)).map (s, ·)) := by
  decide +kernel

end SymPlGH.Paper.Census
