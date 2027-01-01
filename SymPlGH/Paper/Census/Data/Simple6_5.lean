module

public import SymPlGH.Paper.Census.Data.Simple6_5_0
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

def simpleSteps6_5 : List SimpleStepCert :=
  simpleSteps6_5_0

theorem simpleSteps6_5_check : simpleSteps6_5.all (SimpleStepCert.check simple6_4 simple6_5) = true := by
  simp only [simpleSteps6_5, List.all_append, simpleSteps6_5_0_check, Bool.and_self]

/-- Every edge added to every representative of the previous level has a certificate. -/
theorem simpleSteps6_5_cover : simpleSteps6_5.map (fun c => (c.src, c.u, c.w)) =
    (List.range simple6_4.length).flatMap (fun s =>
      (nonEdgesOf (simple6_4.getD s ⟨0, []⟩)).map fun p => (s, p.1, p.2)) := by
  decide +kernel

end SymPlGH.Paper.Census
