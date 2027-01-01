module

public import SymPlGH.Paper.Census.Data.Simple8_7_0
public import SymPlGH.Paper.Census.Data.Simple8_7_1
public import SymPlGH.Paper.Census.Data.Simple8_7_2
public import SymPlGH.Paper.Census.Data.Simple8_7_3
public import SymPlGH.Paper.Census.Data.Simple8_7_4
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

def simpleSteps8_7 : List SimpleStepCert :=
  simpleSteps8_7_0 ++ simpleSteps8_7_1 ++ simpleSteps8_7_2 ++ simpleSteps8_7_3 ++ simpleSteps8_7_4

theorem simpleSteps8_7_check : simpleSteps8_7.all (SimpleStepCert.check simple8_6 simple8_7) = true := by
  simp only [simpleSteps8_7, List.all_append, simpleSteps8_7_0_check, simpleSteps8_7_1_check, simpleSteps8_7_2_check, simpleSteps8_7_3_check, simpleSteps8_7_4_check, Bool.and_self]

/-- Every edge added to every representative of the previous level has a certificate. -/
theorem simpleSteps8_7_cover : simpleSteps8_7.map (fun c => (c.src, c.u, c.w)) =
    (List.range simple8_6.length).flatMap (fun s =>
      (nonEdgesOf (simple8_6.getD s ⟨0, []⟩)).map fun p => (s, p.1, p.2)) := by
  decide +kernel

end SymPlGH.Paper.Census
