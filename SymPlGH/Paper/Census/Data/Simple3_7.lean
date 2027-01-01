module

public import SymPlGH.Paper.Census.Data.SimpleLevels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

def simpleSteps3_7 : List SimpleStepCert :=
  []

theorem simpleSteps3_7_check : simpleSteps3_7.all (SimpleStepCert.check simple3_6 simple3_7) = true := by
  rfl

/-- Every edge added to every representative of the previous level has a certificate. -/
theorem simpleSteps3_7_cover : simpleSteps3_7.map (fun c => (c.src, c.u, c.w)) =
    (List.range simple3_6.length).flatMap (fun s =>
      (nonEdgesOf (simple3_6.getD s ⟨0, []⟩)).map fun p => (s, p.1, p.2)) := by
  decide +kernel

end SymPlGH.Paper.Census
