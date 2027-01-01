module

public import SymPlGH.Paper.Census.Data.Simple7_8_0
public import SymPlGH.Paper.Census.Data.Simple7_8_1
public import SymPlGH.Paper.Census.Data.Simple7_8_2
public import SymPlGH.Paper.Census.Data.Simple7_8_3
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

def simpleSteps7_8 : List SimpleStepCert :=
  simpleSteps7_8_0 ++ simpleSteps7_8_1 ++ simpleSteps7_8_2 ++ simpleSteps7_8_3

theorem simpleSteps7_8_check : simpleSteps7_8.all (SimpleStepCert.check simple7_7 simple7_8) = true := by
  simp only [simpleSteps7_8, List.all_append, simpleSteps7_8_0_check, simpleSteps7_8_1_check, simpleSteps7_8_2_check, simpleSteps7_8_3_check, Bool.and_self]

/-- Every edge added to every representative of the previous level has a certificate. -/
theorem simpleSteps7_8_cover : simpleSteps7_8.map (fun c => (c.src, c.u, c.w)) =
    (List.range simple7_7.length).flatMap (fun s =>
      (nonEdgesOf (simple7_7.getD s ⟨0, []⟩)).map fun p => (s, p.1, p.2)) := by
  decide +kernel

end SymPlGH.Paper.Census
