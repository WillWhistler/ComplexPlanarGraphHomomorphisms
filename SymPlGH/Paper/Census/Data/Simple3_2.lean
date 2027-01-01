module

public import SymPlGH.Paper.Census.Data.Simple3_2_0
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

def simpleSteps3_2 : List SimpleStepCert :=
  simpleSteps3_2_0

theorem simpleSteps3_2_check : simpleSteps3_2.all (SimpleStepCert.check simple3_1 simple3_2) = true := by
  simp only [simpleSteps3_2, List.all_append, simpleSteps3_2_0_check, Bool.and_self]

/-- Every edge added to every representative of the previous level has a certificate. -/
theorem simpleSteps3_2_cover : simpleSteps3_2.map (fun c => (c.src, c.u, c.w)) =
    (List.range simple3_1.length).flatMap (fun s =>
      (nonEdgesOf (simple3_1.getD s ⟨0, []⟩)).map fun p => (s, p.1, p.2)) := by
  decide +kernel

end SymPlGH.Paper.Census
