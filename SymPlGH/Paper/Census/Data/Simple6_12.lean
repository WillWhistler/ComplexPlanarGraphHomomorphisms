module

public import SymPlGH.Paper.Census.Data.Simple6_12_0
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

def simpleSteps6_12 : List SimpleStepCert :=
  simpleSteps6_12_0

theorem simpleSteps6_12_check : simpleSteps6_12.all (SimpleStepCert.check simple6_11 simple6_12) = true := by
  simp only [simpleSteps6_12, List.all_append, simpleSteps6_12_0_check, Bool.and_self]

/-- Every edge added to every representative of the previous level has a certificate. -/
theorem simpleSteps6_12_cover : simpleSteps6_12.map (fun c => (c.src, c.u, c.w)) =
    (List.range simple6_11.length).flatMap (fun s =>
      (nonEdgesOf (simple6_11.getD s ⟨0, []⟩)).map fun p => (s, p.1, p.2)) := by
  decide +kernel

end SymPlGH.Paper.Census
