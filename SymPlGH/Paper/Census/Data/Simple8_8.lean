module

public import SymPlGH.Paper.Census.Data.Simple8_8_0
public import SymPlGH.Paper.Census.Data.Simple8_8_1
public import SymPlGH.Paper.Census.Data.Simple8_8_2
public import SymPlGH.Paper.Census.Data.Simple8_8_3
public import SymPlGH.Paper.Census.Data.Simple8_8_4
public import SymPlGH.Paper.Census.Data.Simple8_8_5
public import SymPlGH.Paper.Census.Data.Simple8_8_6
public import SymPlGH.Paper.Census.Data.Simple8_8_7
public import SymPlGH.Paper.Census.Data.Simple8_8_8
public import SymPlGH.Paper.Census.Data.Simple8_8_9
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

def simpleSteps8_8 : List SimpleStepCert :=
  simpleSteps8_8_0 ++ simpleSteps8_8_1 ++ simpleSteps8_8_2 ++ simpleSteps8_8_3 ++ simpleSteps8_8_4 ++ simpleSteps8_8_5 ++ simpleSteps8_8_6 ++ simpleSteps8_8_7 ++ simpleSteps8_8_8 ++ simpleSteps8_8_9

theorem simpleSteps8_8_check : simpleSteps8_8.all (SimpleStepCert.check simple8_7 simple8_8) = true := by
  simp only [simpleSteps8_8, List.all_append, simpleSteps8_8_0_check, simpleSteps8_8_1_check, simpleSteps8_8_2_check, simpleSteps8_8_3_check, simpleSteps8_8_4_check, simpleSteps8_8_5_check, simpleSteps8_8_6_check, simpleSteps8_8_7_check, simpleSteps8_8_8_check, simpleSteps8_8_9_check, Bool.and_self]

/-- Every edge added to every representative of the previous level has a certificate. -/
theorem simpleSteps8_8_cover : simpleSteps8_8.map (fun c => (c.src, c.u, c.w)) =
    (List.range simple8_7.length).flatMap (fun s =>
      (nonEdgesOf (simple8_7.getD s ⟨0, []⟩)).map fun p => (s, p.1, p.2)) := by
  decide +kernel

end SymPlGH.Paper.Census
