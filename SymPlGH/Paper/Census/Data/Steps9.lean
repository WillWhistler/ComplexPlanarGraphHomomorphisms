module

public import SymPlGH.Paper.Census.Data.Levels

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

/-- The step certificates into the level with 9 edge occurrences. -/
def steps9 : List StepCert :=
  []

theorem steps9_check : steps9.all (StepCert.check level8 level9) = true := by
  rfl

/-- Every operation on every representative of the previous level has a certificate. -/
theorem steps9_cover : steps9.map (fun c => (c.src, c.op)) =
    (List.range level8.length).flatMap (fun s => (opsOf (level8.getD s ⟨0, []⟩)).map (s, ·)) := by
  decide +kernel

end SymPlGH.Paper.Census
