module

public import SymPlGH.Paper.Census.Data.Levels

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

/-- The step certificates into the level with 7 edge occurrences. -/
def steps7 : List StepCert :=
  []

theorem steps7_check : steps7.all (StepCert.check level6 level7) = true := by
  rfl

/-- Every operation on every representative of the previous level has a certificate. -/
theorem steps7_cover : steps7.map (fun c => (c.src, c.op)) =
    (List.range level6.length).flatMap (fun s => (opsOf (level6.getD s ⟨0, []⟩)).map (s, ·)) := by
  decide +kernel

end SymPlGH.Paper.Census
