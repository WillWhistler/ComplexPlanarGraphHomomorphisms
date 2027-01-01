module

public import SymPlGH.Paper.Census.Data.Simple7_9_0
public import SymPlGH.Paper.Census.Data.Simple7_9_1
public import SymPlGH.Paper.Census.Data.Simple7_9_2
public import SymPlGH.Paper.Census.Data.Simple7_9_3
public import SymPlGH.Paper.Census.Data.Simple7_9_4
public import SymPlGH.Paper.Census.Data.Simple7_9_5
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

def simpleSteps7_9 : List SimpleStepCert :=
  simpleSteps7_9_0 ++ simpleSteps7_9_1 ++ simpleSteps7_9_2 ++ simpleSteps7_9_3 ++ simpleSteps7_9_4 ++ simpleSteps7_9_5

theorem simpleSteps7_9_check : simpleSteps7_9.all (SimpleStepCert.check simple7_8 simple7_9) = true := by
  simp only [simpleSteps7_9, List.all_append, simpleSteps7_9_0_check, simpleSteps7_9_1_check, simpleSteps7_9_2_check, simpleSteps7_9_3_check, simpleSteps7_9_4_check, simpleSteps7_9_5_check, Bool.and_self]

/-- Every edge added to every representative of the previous level has a certificate. -/
theorem simpleSteps7_9_cover : simpleSteps7_9.map (fun c => (c.src, c.u, c.w)) =
    (List.range simple7_8.length).flatMap (fun s =>
      (nonEdgesOf (simple7_8.getD s ⟨0, []⟩)).map fun p => (s, p.1, p.2)) := by
  decide +kernel

end SymPlGH.Paper.Census
