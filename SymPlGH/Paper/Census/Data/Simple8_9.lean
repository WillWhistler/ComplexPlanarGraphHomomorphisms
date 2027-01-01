module

public import SymPlGH.Paper.Census.Data.Simple8_9_0
public import SymPlGH.Paper.Census.Data.Simple8_9_1
public import SymPlGH.Paper.Census.Data.Simple8_9_2
public import SymPlGH.Paper.Census.Data.Simple8_9_3
public import SymPlGH.Paper.Census.Data.Simple8_9_4
public import SymPlGH.Paper.Census.Data.Simple8_9_5
public import SymPlGH.Paper.Census.Data.Simple8_9_6
public import SymPlGH.Paper.Census.Data.Simple8_9_7
public import SymPlGH.Paper.Census.Data.Simple8_9_8
public import SymPlGH.Paper.Census.Data.Simple8_9_9
public import SymPlGH.Paper.Census.Data.Simple8_9_10
public import SymPlGH.Paper.Census.Data.Simple8_9_11
public import SymPlGH.Paper.Census.Data.Simple8_9_12
public import SymPlGH.Paper.Census.Data.Simple8_9_13
public import SymPlGH.Paper.Census.Data.Simple8_9_14
public import SymPlGH.Paper.Census.Data.Simple8_9_15
public import SymPlGH.Paper.Census.Data.Simple8_9_16
public import SymPlGH.Paper.Census.Data.Simple8_9_17
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

def simpleSteps8_9 : List SimpleStepCert :=
  simpleSteps8_9_0 ++ simpleSteps8_9_1 ++ simpleSteps8_9_2 ++ simpleSteps8_9_3 ++ simpleSteps8_9_4 ++ simpleSteps8_9_5 ++ simpleSteps8_9_6 ++ simpleSteps8_9_7 ++ simpleSteps8_9_8 ++ simpleSteps8_9_9 ++ simpleSteps8_9_10 ++ simpleSteps8_9_11 ++ simpleSteps8_9_12 ++ simpleSteps8_9_13 ++ simpleSteps8_9_14 ++ simpleSteps8_9_15 ++ simpleSteps8_9_16 ++ simpleSteps8_9_17

theorem simpleSteps8_9_check : simpleSteps8_9.all (SimpleStepCert.check simple8_8 simple8_9) = true := by
  simp only [simpleSteps8_9, List.all_append, simpleSteps8_9_0_check, simpleSteps8_9_1_check, simpleSteps8_9_2_check, simpleSteps8_9_3_check, simpleSteps8_9_4_check, simpleSteps8_9_5_check, simpleSteps8_9_6_check, simpleSteps8_9_7_check, simpleSteps8_9_8_check, simpleSteps8_9_9_check, simpleSteps8_9_10_check, simpleSteps8_9_11_check, simpleSteps8_9_12_check, simpleSteps8_9_13_check, simpleSteps8_9_14_check, simpleSteps8_9_15_check, simpleSteps8_9_16_check, simpleSteps8_9_17_check, Bool.and_self]

/-- Every edge added to every representative of the previous level has a certificate. -/
theorem simpleSteps8_9_cover : simpleSteps8_9.map (fun c => (c.src, c.u, c.w)) =
    (List.range simple8_8.length).flatMap (fun s =>
      (nonEdgesOf (simple8_8.getD s ⟨0, []⟩)).map fun p => (s, p.1, p.2)) := by
  decide +kernel

end SymPlGH.Paper.Census
