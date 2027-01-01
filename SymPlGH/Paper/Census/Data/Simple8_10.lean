module

public import SymPlGH.Paper.Census.Data.Simple8_10_0
public import SymPlGH.Paper.Census.Data.Simple8_10_1
public import SymPlGH.Paper.Census.Data.Simple8_10_2
public import SymPlGH.Paper.Census.Data.Simple8_10_3
public import SymPlGH.Paper.Census.Data.Simple8_10_4
public import SymPlGH.Paper.Census.Data.Simple8_10_5
public import SymPlGH.Paper.Census.Data.Simple8_10_6
public import SymPlGH.Paper.Census.Data.Simple8_10_7
public import SymPlGH.Paper.Census.Data.Simple8_10_8
public import SymPlGH.Paper.Census.Data.Simple8_10_9
public import SymPlGH.Paper.Census.Data.Simple8_10_10
public import SymPlGH.Paper.Census.Data.Simple8_10_11
public import SymPlGH.Paper.Census.Data.Simple8_10_12
public import SymPlGH.Paper.Census.Data.Simple8_10_13
public import SymPlGH.Paper.Census.Data.Simple8_10_14
public import SymPlGH.Paper.Census.Data.Simple8_10_15
public import SymPlGH.Paper.Census.Data.Simple8_10_16
public import SymPlGH.Paper.Census.Data.Simple8_10_17
public import SymPlGH.Paper.Census.Data.Simple8_10_18
public import SymPlGH.Paper.Census.Data.Simple8_10_19
public import SymPlGH.Paper.Census.Data.Simple8_10_20
public import SymPlGH.Paper.Census.Data.Simple8_10_21
public import SymPlGH.Paper.Census.Data.Simple8_10_22
public import SymPlGH.Paper.Census.Data.Simple8_10_23
public import SymPlGH.Paper.Census.Data.Simple8_10_24
public import SymPlGH.Paper.Census.Data.Simple8_10_25
public import SymPlGH.Paper.Census.Data.Simple8_10_26
public import SymPlGH.Paper.Census.Data.Simple8_10_27
public import SymPlGH.Paper.Census.Data.Simple8_10_28
public import SymPlGH.Paper.Census.Data.Simple8_10_29
public import SymPlGH.Paper.Census.Data.Simple8_10_30
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

def simpleSteps8_10 : List SimpleStepCert :=
  simpleSteps8_10_0 ++ simpleSteps8_10_1 ++ simpleSteps8_10_2 ++ simpleSteps8_10_3 ++ simpleSteps8_10_4 ++ simpleSteps8_10_5 ++ simpleSteps8_10_6 ++ simpleSteps8_10_7 ++ simpleSteps8_10_8 ++ simpleSteps8_10_9 ++ simpleSteps8_10_10 ++ simpleSteps8_10_11 ++ simpleSteps8_10_12 ++ simpleSteps8_10_13 ++ simpleSteps8_10_14 ++ simpleSteps8_10_15 ++ simpleSteps8_10_16 ++ simpleSteps8_10_17 ++ simpleSteps8_10_18 ++ simpleSteps8_10_19 ++ simpleSteps8_10_20 ++ simpleSteps8_10_21 ++ simpleSteps8_10_22 ++ simpleSteps8_10_23 ++ simpleSteps8_10_24 ++ simpleSteps8_10_25 ++ simpleSteps8_10_26 ++ simpleSteps8_10_27 ++ simpleSteps8_10_28 ++ simpleSteps8_10_29 ++ simpleSteps8_10_30

theorem simpleSteps8_10_check : simpleSteps8_10.all (SimpleStepCert.check simple8_9 simple8_10) = true := by
  simp only [simpleSteps8_10, List.all_append, simpleSteps8_10_0_check, simpleSteps8_10_1_check, simpleSteps8_10_2_check, simpleSteps8_10_3_check, simpleSteps8_10_4_check, simpleSteps8_10_5_check, simpleSteps8_10_6_check, simpleSteps8_10_7_check, simpleSteps8_10_8_check, simpleSteps8_10_9_check, simpleSteps8_10_10_check, simpleSteps8_10_11_check, simpleSteps8_10_12_check, simpleSteps8_10_13_check, simpleSteps8_10_14_check, simpleSteps8_10_15_check, simpleSteps8_10_16_check, simpleSteps8_10_17_check, simpleSteps8_10_18_check, simpleSteps8_10_19_check, simpleSteps8_10_20_check, simpleSteps8_10_21_check, simpleSteps8_10_22_check, simpleSteps8_10_23_check, simpleSteps8_10_24_check, simpleSteps8_10_25_check, simpleSteps8_10_26_check, simpleSteps8_10_27_check, simpleSteps8_10_28_check, simpleSteps8_10_29_check, simpleSteps8_10_30_check, Bool.and_self]

/-- Every edge added to every representative of the previous level has a certificate. -/
theorem simpleSteps8_10_cover : simpleSteps8_10.map (fun c => (c.src, c.u, c.w)) =
    (List.range simple8_9.length).flatMap (fun s =>
      (nonEdgesOf (simple8_9.getD s ⟨0, []⟩)).map fun p => (s, p.1, p.2)) := by
  decide +kernel

end SymPlGH.Paper.Census
