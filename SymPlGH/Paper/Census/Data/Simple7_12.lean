module

public import SymPlGH.Paper.Census.Data.Simple7_12_0
public import SymPlGH.Paper.Census.Data.Simple7_12_1
public import SymPlGH.Paper.Census.Data.Simple7_12_2
public import SymPlGH.Paper.Census.Data.Simple7_12_3
public import SymPlGH.Paper.Census.Data.Simple7_12_4
public import SymPlGH.Paper.Census.Data.Simple7_12_5
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

def simpleSteps7_12 : List SimpleStepCert :=
  simpleSteps7_12_0 ++ simpleSteps7_12_1 ++ simpleSteps7_12_2 ++ simpleSteps7_12_3 ++ simpleSteps7_12_4 ++ simpleSteps7_12_5

theorem simpleSteps7_12_check : simpleSteps7_12.all (SimpleStepCert.check simple7_11 simple7_12) = true := by
  simp only [simpleSteps7_12, List.all_append, simpleSteps7_12_0_check, simpleSteps7_12_1_check, simpleSteps7_12_2_check, simpleSteps7_12_3_check, simpleSteps7_12_4_check, simpleSteps7_12_5_check, Bool.and_self]

/-- Every edge added to every representative of the previous level has a certificate. -/
theorem simpleSteps7_12_cover : simpleSteps7_12.map (fun c => (c.src, c.u, c.w)) =
    (List.range simple7_11.length).flatMap (fun s =>
      (nonEdgesOf (simple7_11.getD s ⟨0, []⟩)).map fun p => (s, p.1, p.2)) := by
  decide +kernel

end SymPlGH.Paper.Census
