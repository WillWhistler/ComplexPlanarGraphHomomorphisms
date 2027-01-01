module

public import SymPlGH.Paper.Census.Data.Simple7_5_0
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

def simpleSteps7_5 : List SimpleStepCert :=
  simpleSteps7_5_0

theorem simpleSteps7_5_check : simpleSteps7_5.all (SimpleStepCert.check simple7_4 simple7_5) = true := by
  simp only [simpleSteps7_5, List.all_append, simpleSteps7_5_0_check, Bool.and_self]

/-- Every edge added to every representative of the previous level has a certificate. -/
theorem simpleSteps7_5_cover : simpleSteps7_5.map (fun c => (c.src, c.u, c.w)) =
    (List.range simple7_4.length).flatMap (fun s =>
      (nonEdgesOf (simple7_4.getD s ⟨0, []⟩)).map fun p => (s, p.1, p.2)) := by
  decide +kernel

end SymPlGH.Paper.Census
