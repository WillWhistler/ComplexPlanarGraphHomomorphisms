module

public import SymPlGH.Paper.Census.Data.Simple6_11_0
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

def simpleSteps6_11 : List SimpleStepCert :=
  simpleSteps6_11_0

theorem simpleSteps6_11_check : simpleSteps6_11.all (SimpleStepCert.check simple6_10 simple6_11) = true := by
  simp only [simpleSteps6_11, List.all_append, simpleSteps6_11_0_check, Bool.and_self]

/-- Every edge added to every representative of the previous level has a certificate. -/
theorem simpleSteps6_11_cover : simpleSteps6_11.map (fun c => (c.src, c.u, c.w)) =
    (List.range simple6_10.length).flatMap (fun s =>
      (nonEdgesOf (simple6_10.getD s ⟨0, []⟩)).map fun p => (s, p.1, p.2)) := by
  decide +kernel

end SymPlGH.Paper.Census
