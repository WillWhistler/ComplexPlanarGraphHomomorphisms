module

public import SymPlGH.Paper.Census.Data.SimpleLevels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

def simpleSteps3_9 : List SimpleStepCert :=
  []

theorem simpleSteps3_9_check : simpleSteps3_9.all (SimpleStepCert.check simple3_8 simple3_9) = true := by
  rfl

/-- Every edge added to every representative of the previous level has a certificate. -/
theorem simpleSteps3_9_cover : simpleSteps3_9.map (fun c => (c.src, c.u, c.w)) =
    (List.range simple3_8.length).flatMap (fun s =>
      (nonEdgesOf (simple3_8.getD s ⟨0, []⟩)).map fun p => (s, p.1, p.2)) := by
  decide +kernel

end SymPlGH.Paper.Census
