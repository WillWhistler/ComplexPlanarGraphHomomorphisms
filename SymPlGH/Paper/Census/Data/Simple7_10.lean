module

public import SymPlGH.Paper.Census.Data.Simple7_10_0
public import SymPlGH.Paper.Census.Data.Simple7_10_1
public import SymPlGH.Paper.Census.Data.Simple7_10_2
public import SymPlGH.Paper.Census.Data.Simple7_10_3
public import SymPlGH.Paper.Census.Data.Simple7_10_4
public import SymPlGH.Paper.Census.Data.Simple7_10_5
public import SymPlGH.Paper.Census.Data.Simple7_10_6
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

def simpleSteps7_10 : List SimpleStepCert :=
  simpleSteps7_10_0 ++ simpleSteps7_10_1 ++ simpleSteps7_10_2 ++ simpleSteps7_10_3 ++ simpleSteps7_10_4 ++ simpleSteps7_10_5 ++ simpleSteps7_10_6

theorem simpleSteps7_10_check : simpleSteps7_10.all (SimpleStepCert.check simple7_9 simple7_10) = true := by
  simp only [simpleSteps7_10, List.all_append, simpleSteps7_10_0_check, simpleSteps7_10_1_check, simpleSteps7_10_2_check, simpleSteps7_10_3_check, simpleSteps7_10_4_check, simpleSteps7_10_5_check, simpleSteps7_10_6_check, Bool.and_self]

/-- Every edge added to every representative of the previous level has a certificate. -/
theorem simpleSteps7_10_cover : simpleSteps7_10.map (fun c => (c.src, c.u, c.w)) =
    (List.range simple7_9.length).flatMap (fun s =>
      (nonEdgesOf (simple7_9.getD s ⟨0, []⟩)).map fun p => (s, p.1, p.2)) := by
  decide +kernel

end SymPlGH.Paper.Census
