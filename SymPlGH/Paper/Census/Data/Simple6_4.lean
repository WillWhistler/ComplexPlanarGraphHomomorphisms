module

public import SymPlGH.Paper.Census.Data.Simple6_4_0
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

def simpleSteps6_4 : List SimpleStepCert :=
  simpleSteps6_4_0

theorem simpleSteps6_4_check : simpleSteps6_4.all (SimpleStepCert.check simple6_3 simple6_4) = true := by
  simp only [simpleSteps6_4, List.all_append, simpleSteps6_4_0_check, Bool.and_self]

/-- Every edge added to every representative of the previous level has a certificate. -/
theorem simpleSteps6_4_cover : simpleSteps6_4.map (fun c => (c.src, c.u, c.w)) =
    (List.range simple6_3.length).flatMap (fun s =>
      (nonEdgesOf (simple6_3.getD s ⟨0, []⟩)).map fun p => (s, p.1, p.2)) := by
  decide +kernel

end SymPlGH.Paper.Census
