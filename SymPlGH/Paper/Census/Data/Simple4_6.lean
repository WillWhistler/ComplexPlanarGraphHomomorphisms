module

public import SymPlGH.Paper.Census.Data.Simple4_6_0
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

def simpleSteps4_6 : List SimpleStepCert :=
  simpleSteps4_6_0

theorem simpleSteps4_6_check : simpleSteps4_6.all (SimpleStepCert.check simple4_5 simple4_6) = true := by
  simp only [simpleSteps4_6, List.all_append, simpleSteps4_6_0_check, Bool.and_self]

/-- Every edge added to every representative of the previous level has a certificate. -/
theorem simpleSteps4_6_cover : simpleSteps4_6.map (fun c => (c.src, c.u, c.w)) =
    (List.range simple4_5.length).flatMap (fun s =>
      (nonEdgesOf (simple4_5.getD s ⟨0, []⟩)).map fun p => (s, p.1, p.2)) := by
  decide +kernel

end SymPlGH.Paper.Census
