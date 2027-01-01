module

public import SymPlGH.Paper.Census.Data.SimpleLevels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

def simpleSteps3_13 : List SimpleStepCert :=
  []

theorem simpleSteps3_13_check : simpleSteps3_13.all (SimpleStepCert.check simple3_12 simple3_13) = true := by
  rfl

/-- Every edge added to every representative of the previous level has a certificate. -/
theorem simpleSteps3_13_cover : simpleSteps3_13.map (fun c => (c.src, c.u, c.w)) =
    (List.range simple3_12.length).flatMap (fun s =>
      (nonEdgesOf (simple3_12.getD s ⟨0, []⟩)).map fun p => (s, p.1, p.2)) := by
  decide +kernel

end SymPlGH.Paper.Census
