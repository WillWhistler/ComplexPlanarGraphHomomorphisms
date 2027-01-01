module

public import SymPlGH.Paper.Census.Data.Levels

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

/-- The step certificates into the level with 8 edge occurrences. -/
def steps8 : List StepCert :=
  []

theorem steps8_check : steps8.all (StepCert.check level7 level8) = true := by
  rfl

/-- Every operation on every representative of the previous level has a certificate. -/
theorem steps8_cover : steps8.map (fun c => (c.src, c.op)) =
    (List.range level7.length).flatMap (fun s => (opsOf (level7.getD s ⟨0, []⟩)).map (s, ·)) := by
  decide +kernel

end SymPlGH.Paper.Census
