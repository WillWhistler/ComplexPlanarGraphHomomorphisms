module

public import SymPlGH.Paper.Census.Data.SimpleLevels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

def simpleSteps3_4 : List SimpleStepCert :=
  []

theorem simpleSteps3_4_check : simpleSteps3_4.all (SimpleStepCert.check simple3_3 simple3_4) = true := by
  rfl

/-- Every edge added to every representative of the previous level has a certificate. -/
theorem simpleSteps3_4_cover : simpleSteps3_4.map (fun c => (c.src, c.u, c.w)) =
    (List.range simple3_3.length).flatMap (fun s =>
      (nonEdgesOf (simple3_3.getD s ⟨0, []⟩)).map fun p => (s, p.1, p.2)) := by
  decide +kernel

end SymPlGH.Paper.Census
