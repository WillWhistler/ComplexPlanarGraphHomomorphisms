module

public import SymPlGH.Paper.Census.Data.Simple7_7_0
public import SymPlGH.Paper.Census.Data.Simple7_7_1
public import SymPlGH.Paper.Census.Data.Simple7_7_2
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

def simpleSteps7_7 : List SimpleStepCert :=
  simpleSteps7_7_0 ++ simpleSteps7_7_1 ++ simpleSteps7_7_2

theorem simpleSteps7_7_check : simpleSteps7_7.all (SimpleStepCert.check simple7_6 simple7_7) = true := by
  simp only [simpleSteps7_7, List.all_append, simpleSteps7_7_0_check, simpleSteps7_7_1_check, simpleSteps7_7_2_check, Bool.and_self]

/-- Every edge added to every representative of the previous level has a certificate. -/
theorem simpleSteps7_7_cover : simpleSteps7_7.map (fun c => (c.src, c.u, c.w)) =
    (List.range simple7_6.length).flatMap (fun s =>
      (nonEdgesOf (simple7_6.getD s ⟨0, []⟩)).map fun p => (s, p.1, p.2)) := by
  decide +kernel

end SymPlGH.Paper.Census
