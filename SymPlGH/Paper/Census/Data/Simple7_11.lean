module

public import SymPlGH.Paper.Census.Data.Simple7_11_0
public import SymPlGH.Paper.Census.Data.Simple7_11_1
public import SymPlGH.Paper.Census.Data.Simple7_11_2
public import SymPlGH.Paper.Census.Data.Simple7_11_3
public import SymPlGH.Paper.Census.Data.Simple7_11_4
public import SymPlGH.Paper.Census.Data.Simple7_11_5
public import SymPlGH.Paper.Census.Data.Simple7_11_6
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

def simpleSteps7_11 : List SimpleStepCert :=
  simpleSteps7_11_0 ++ simpleSteps7_11_1 ++ simpleSteps7_11_2 ++ simpleSteps7_11_3 ++ simpleSteps7_11_4 ++ simpleSteps7_11_5 ++ simpleSteps7_11_6

theorem simpleSteps7_11_check : simpleSteps7_11.all (SimpleStepCert.check simple7_10 simple7_11) = true := by
  simp only [simpleSteps7_11, List.all_append, simpleSteps7_11_0_check, simpleSteps7_11_1_check, simpleSteps7_11_2_check, simpleSteps7_11_3_check, simpleSteps7_11_4_check, simpleSteps7_11_5_check, simpleSteps7_11_6_check, Bool.and_self]

/-- Every edge added to every representative of the previous level has a certificate. -/
theorem simpleSteps7_11_cover : simpleSteps7_11.map (fun c => (c.src, c.u, c.w)) =
    (List.range simple7_10.length).flatMap (fun s =>
      (nonEdgesOf (simple7_10.getD s ⟨0, []⟩)).map fun p => (s, p.1, p.2)) := by
  decide +kernel

end SymPlGH.Paper.Census
