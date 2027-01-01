module

public import SymPlGH.Paper.Census.Data.Simple7_6_0
public import SymPlGH.Paper.Census.Data.Simple7_6_1
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

def simpleSteps7_6 : List SimpleStepCert :=
  simpleSteps7_6_0 ++ simpleSteps7_6_1

theorem simpleSteps7_6_check : simpleSteps7_6.all (SimpleStepCert.check simple7_5 simple7_6) = true := by
  simp only [simpleSteps7_6, List.all_append, simpleSteps7_6_0_check, simpleSteps7_6_1_check, Bool.and_self]

/-- Every edge added to every representative of the previous level has a certificate. -/
theorem simpleSteps7_6_cover : simpleSteps7_6.map (fun c => (c.src, c.u, c.w)) =
    (List.range simple7_5.length).flatMap (fun s =>
      (nonEdgesOf (simple7_5.getD s ⟨0, []⟩)).map fun p => (s, p.1, p.2)) := by
  decide +kernel

end SymPlGH.Paper.Census
