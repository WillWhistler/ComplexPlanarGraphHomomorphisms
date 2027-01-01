module

public import SymPlGH.Paper.Census.Data.Simple7_13_0
public import SymPlGH.Paper.Census.Data.Simple7_13_1
public import SymPlGH.Paper.Census.Data.Simple7_13_2
public import SymPlGH.Paper.Census.Data.Simple7_13_3
public import SymPlGH.Paper.Census.Data.Simple7_13_4
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

def simpleSteps7_13 : List SimpleStepCert :=
  simpleSteps7_13_0 ++ simpleSteps7_13_1 ++ simpleSteps7_13_2 ++ simpleSteps7_13_3 ++ simpleSteps7_13_4

theorem simpleSteps7_13_check : simpleSteps7_13.all (SimpleStepCert.check simple7_12 simple7_13) = true := by
  simp only [simpleSteps7_13, List.all_append, simpleSteps7_13_0_check, simpleSteps7_13_1_check, simpleSteps7_13_2_check, simpleSteps7_13_3_check, simpleSteps7_13_4_check, Bool.and_self]

/-- Every edge added to every representative of the previous level has a certificate. -/
theorem simpleSteps7_13_cover : simpleSteps7_13.map (fun c => (c.src, c.u, c.w)) =
    (List.range simple7_12.length).flatMap (fun s =>
      (nonEdgesOf (simple7_12.getD s ⟨0, []⟩)).map fun p => (s, p.1, p.2)) := by
  decide +kernel

end SymPlGH.Paper.Census
