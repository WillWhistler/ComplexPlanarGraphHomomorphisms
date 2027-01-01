module

public import SymPlGH.Paper.Census.Data.Simple6_3_0
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

def simpleSteps6_3 : List SimpleStepCert :=
  simpleSteps6_3_0

theorem simpleSteps6_3_check : simpleSteps6_3.all (SimpleStepCert.check simple6_2 simple6_3) = true := by
  simp only [simpleSteps6_3, List.all_append, simpleSteps6_3_0_check, Bool.and_self]

/-- Every edge added to every representative of the previous level has a certificate. -/
theorem simpleSteps6_3_cover : simpleSteps6_3.map (fun c => (c.src, c.u, c.w)) =
    (List.range simple6_2.length).flatMap (fun s =>
      (nonEdgesOf (simple6_2.getD s ⟨0, []⟩)).map fun p => (s, p.1, p.2)) := by
  decide +kernel

end SymPlGH.Paper.Census
