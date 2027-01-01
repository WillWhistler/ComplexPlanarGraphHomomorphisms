module

public import SymPlGH.Paper.Census.Data.Simple4_4_0
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

def simpleSteps4_4 : List SimpleStepCert :=
  simpleSteps4_4_0

theorem simpleSteps4_4_check : simpleSteps4_4.all (SimpleStepCert.check simple4_3 simple4_4) = true := by
  simp only [simpleSteps4_4, List.all_append, simpleSteps4_4_0_check, Bool.and_self]

/-- Every edge added to every representative of the previous level has a certificate. -/
theorem simpleSteps4_4_cover : simpleSteps4_4.map (fun c => (c.src, c.u, c.w)) =
    (List.range simple4_3.length).flatMap (fun s =>
      (nonEdgesOf (simple4_3.getD s ⟨0, []⟩)).map fun p => (s, p.1, p.2)) := by
  decide +kernel

end SymPlGH.Paper.Census
