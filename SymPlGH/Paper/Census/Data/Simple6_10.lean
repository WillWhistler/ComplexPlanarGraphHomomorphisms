module

public import SymPlGH.Paper.Census.Data.Simple6_10_0
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

def simpleSteps6_10 : List SimpleStepCert :=
  simpleSteps6_10_0

theorem simpleSteps6_10_check : simpleSteps6_10.all (SimpleStepCert.check simple6_9 simple6_10) = true := by
  simp only [simpleSteps6_10, List.all_append, simpleSteps6_10_0_check, Bool.and_self]

/-- Every edge added to every representative of the previous level has a certificate. -/
theorem simpleSteps6_10_cover : simpleSteps6_10.map (fun c => (c.src, c.u, c.w)) =
    (List.range simple6_9.length).flatMap (fun s =>
      (nonEdgesOf (simple6_9.getD s ⟨0, []⟩)).map fun p => (s, p.1, p.2)) := by
  decide +kernel

end SymPlGH.Paper.Census
