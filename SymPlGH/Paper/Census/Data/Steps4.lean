module

public import SymPlGH.Paper.Census.Data.Levels

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

/-- The step certificates into the level with 4 edge occurrences. -/
def steps4 : List StepCert :=
  []

theorem steps4_check : steps4.all (StepCert.check level3 level4) = true := by
  rfl

/-- Every operation on every representative of the previous level has a certificate. -/
theorem steps4_cover : steps4.map (fun c => (c.src, c.op)) =
    (List.range level3.length).flatMap (fun s => (opsOf (level3.getD s ⟨0, []⟩)).map (s, ·)) := by
  decide +kernel

end SymPlGH.Paper.Census
