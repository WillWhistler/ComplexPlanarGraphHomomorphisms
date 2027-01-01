module

public import SymPlGH.Paper.Census.Data.SimpleLevels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

def simpleSteps3_10 : List SimpleStepCert :=
  []

theorem simpleSteps3_10_check : simpleSteps3_10.all (SimpleStepCert.check simple3_9 simple3_10) = true := by
  rfl

/-- Every edge added to every representative of the previous level has a certificate. -/
theorem simpleSteps3_10_cover : simpleSteps3_10.map (fun c => (c.src, c.u, c.w)) =
    (List.range simple3_9.length).flatMap (fun s =>
      (nonEdgesOf (simple3_9.getD s ⟨0, []⟩)).map fun p => (s, p.1, p.2)) := by
  decide +kernel

end SymPlGH.Paper.Census
