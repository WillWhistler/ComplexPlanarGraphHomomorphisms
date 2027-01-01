module

public import SymPlGH.Paper.Census.Data.Levels

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

/-- The step certificates into the level with 6 edge occurrences. -/
def steps6 : List StepCert :=
  []

theorem steps6_check : steps6.all (StepCert.check level5 level6) = true := by
  rfl

/-- Every operation on every representative of the previous level has a certificate. -/
theorem steps6_cover : steps6.map (fun c => (c.src, c.op)) =
    (List.range level5.length).flatMap (fun s => (opsOf (level5.getD s ⟨0, []⟩)).map (s, ·)) := by
  decide +kernel

end SymPlGH.Paper.Census
