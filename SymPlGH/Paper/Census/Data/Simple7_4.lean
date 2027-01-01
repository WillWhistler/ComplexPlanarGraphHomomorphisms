module

public import SymPlGH.Paper.Census.Data.Simple7_4_0
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

def simpleSteps7_4 : List SimpleStepCert :=
  simpleSteps7_4_0

theorem simpleSteps7_4_check : simpleSteps7_4.all (SimpleStepCert.check simple7_3 simple7_4) = true := by
  simp only [simpleSteps7_4, List.all_append, simpleSteps7_4_0_check, Bool.and_self]

/-- Every edge added to every representative of the previous level has a certificate. -/
theorem simpleSteps7_4_cover : simpleSteps7_4.map (fun c => (c.src, c.u, c.w)) =
    (List.range simple7_3.length).flatMap (fun s =>
      (nonEdgesOf (simple7_3.getD s ⟨0, []⟩)).map fun p => (s, p.1, p.2)) := by
  decide +kernel

end SymPlGH.Paper.Census
