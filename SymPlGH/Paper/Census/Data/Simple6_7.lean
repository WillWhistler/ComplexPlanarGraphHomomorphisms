module

public import SymPlGH.Paper.Census.Data.Simple6_7_0
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

def simpleSteps6_7 : List SimpleStepCert :=
  simpleSteps6_7_0

theorem simpleSteps6_7_check : simpleSteps6_7.all (SimpleStepCert.check simple6_6 simple6_7) = true := by
  simp only [simpleSteps6_7, List.all_append, simpleSteps6_7_0_check, Bool.and_self]

/-- Every edge added to every representative of the previous level has a certificate. -/
theorem simpleSteps6_7_cover : simpleSteps6_7.map (fun c => (c.src, c.u, c.w)) =
    (List.range simple6_6.length).flatMap (fun s =>
      (nonEdgesOf (simple6_6.getD s ⟨0, []⟩)).map fun p => (s, p.1, p.2)) := by
  decide +kernel

end SymPlGH.Paper.Census
