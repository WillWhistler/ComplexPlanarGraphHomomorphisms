module

public import SymPlGH.Paper.Census.Data.Simple3_1_0
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

def simpleSteps3_1 : List SimpleStepCert :=
  simpleSteps3_1_0

theorem simpleSteps3_1_check : simpleSteps3_1.all (SimpleStepCert.check simple3_0 simple3_1) = true := by
  simp only [simpleSteps3_1, List.all_append, simpleSteps3_1_0_check, Bool.and_self]

/-- Every edge added to every representative of the previous level has a certificate. -/
theorem simpleSteps3_1_cover : simpleSteps3_1.map (fun c => (c.src, c.u, c.w)) =
    (List.range simple3_0.length).flatMap (fun s =>
      (nonEdgesOf (simple3_0.getD s ⟨0, []⟩)).map fun p => (s, p.1, p.2)) := by
  decide +kernel

end SymPlGH.Paper.Census
