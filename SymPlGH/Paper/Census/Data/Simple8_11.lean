module

public import SymPlGH.Paper.Census.Data.Simple8_11_0
public import SymPlGH.Paper.Census.Data.Simple8_11_1
public import SymPlGH.Paper.Census.Data.Simple8_11_2
public import SymPlGH.Paper.Census.Data.Simple8_11_3
public import SymPlGH.Paper.Census.Data.Simple8_11_4
public import SymPlGH.Paper.Census.Data.Simple8_11_5
public import SymPlGH.Paper.Census.Data.Simple8_11_6
public import SymPlGH.Paper.Census.Data.Simple8_11_7
public import SymPlGH.Paper.Census.Data.Simple8_11_8
public import SymPlGH.Paper.Census.Data.Simple8_11_9
public import SymPlGH.Paper.Census.Data.Simple8_11_10
public import SymPlGH.Paper.Census.Data.Simple8_11_11
public import SymPlGH.Paper.Census.Data.Simple8_11_12
public import SymPlGH.Paper.Census.Data.Simple8_11_13
public import SymPlGH.Paper.Census.Data.Simple8_11_14
public import SymPlGH.Paper.Census.Data.Simple8_11_15
public import SymPlGH.Paper.Census.Data.Simple8_11_16
public import SymPlGH.Paper.Census.Data.Simple8_11_17
public import SymPlGH.Paper.Census.Data.Simple8_11_18
public import SymPlGH.Paper.Census.Data.Simple8_11_19
public import SymPlGH.Paper.Census.Data.Simple8_11_20
public import SymPlGH.Paper.Census.Data.Simple8_11_21
public import SymPlGH.Paper.Census.Data.Simple8_11_22
public import SymPlGH.Paper.Census.Data.Simple8_11_23
public import SymPlGH.Paper.Census.Data.Simple8_11_24
public import SymPlGH.Paper.Census.Data.Simple8_11_25
public import SymPlGH.Paper.Census.Data.Simple8_11_26
public import SymPlGH.Paper.Census.Data.Simple8_11_27
public import SymPlGH.Paper.Census.Data.Simple8_11_28
public import SymPlGH.Paper.Census.Data.Simple8_11_29
public import SymPlGH.Paper.Census.Data.Simple8_11_30
public import SymPlGH.Paper.Census.Data.Simple8_11_31
public import SymPlGH.Paper.Census.Data.Simple8_11_32
public import SymPlGH.Paper.Census.Data.Simple8_11_33
public import SymPlGH.Paper.Census.Data.Simple8_11_34
public import SymPlGH.Paper.Census.Data.Simple8_11_35
public import SymPlGH.Paper.Census.Data.Simple8_11_36
public import SymPlGH.Paper.Census.Data.Simple8_11_37
public import SymPlGH.Paper.Census.Data.Simple8_11_38
public import SymPlGH.Paper.Census.Data.Simple8_11_39
public import SymPlGH.Paper.Census.Data.Simple8_11_40
public import SymPlGH.Paper.Census.Data.Simple8_11_41
public import SymPlGH.Paper.Census.Data.Simple8_11_42
public import SymPlGH.Paper.Census.Data.Simple8_11_43
public import SymPlGH.Paper.Census.Data.Simple8_11_44
public import SymPlGH.Paper.Census.Data.Simple8_11_45
public import SymPlGH.Paper.Census.Data.Simple8_11_46
public import SymPlGH.Paper.Census.Data.Simple8_11_47
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

def simpleSteps8_11 : List SimpleStepCert :=
  simpleSteps8_11_0 ++ simpleSteps8_11_1 ++ simpleSteps8_11_2 ++ simpleSteps8_11_3 ++ simpleSteps8_11_4 ++ simpleSteps8_11_5 ++ simpleSteps8_11_6 ++ simpleSteps8_11_7 ++ simpleSteps8_11_8 ++ simpleSteps8_11_9 ++ simpleSteps8_11_10 ++ simpleSteps8_11_11 ++ simpleSteps8_11_12 ++ simpleSteps8_11_13 ++ simpleSteps8_11_14 ++ simpleSteps8_11_15 ++ simpleSteps8_11_16 ++ simpleSteps8_11_17 ++ simpleSteps8_11_18 ++ simpleSteps8_11_19 ++ simpleSteps8_11_20 ++ simpleSteps8_11_21 ++ simpleSteps8_11_22 ++ simpleSteps8_11_23 ++ simpleSteps8_11_24 ++ simpleSteps8_11_25 ++ simpleSteps8_11_26 ++ simpleSteps8_11_27 ++ simpleSteps8_11_28 ++ simpleSteps8_11_29 ++ simpleSteps8_11_30 ++ simpleSteps8_11_31 ++ simpleSteps8_11_32 ++ simpleSteps8_11_33 ++ simpleSteps8_11_34 ++ simpleSteps8_11_35 ++ simpleSteps8_11_36 ++ simpleSteps8_11_37 ++ simpleSteps8_11_38 ++ simpleSteps8_11_39 ++ simpleSteps8_11_40 ++ simpleSteps8_11_41 ++ simpleSteps8_11_42 ++ simpleSteps8_11_43 ++ simpleSteps8_11_44 ++ simpleSteps8_11_45 ++ simpleSteps8_11_46 ++ simpleSteps8_11_47

theorem simpleSteps8_11_check : simpleSteps8_11.all (SimpleStepCert.check simple8_10 simple8_11) = true := by
  simp only [simpleSteps8_11, List.all_append, simpleSteps8_11_0_check, simpleSteps8_11_1_check, simpleSteps8_11_2_check, simpleSteps8_11_3_check, simpleSteps8_11_4_check, simpleSteps8_11_5_check, simpleSteps8_11_6_check, simpleSteps8_11_7_check, simpleSteps8_11_8_check, simpleSteps8_11_9_check, simpleSteps8_11_10_check, simpleSteps8_11_11_check, simpleSteps8_11_12_check, simpleSteps8_11_13_check, simpleSteps8_11_14_check, simpleSteps8_11_15_check, simpleSteps8_11_16_check, simpleSteps8_11_17_check, simpleSteps8_11_18_check, simpleSteps8_11_19_check, simpleSteps8_11_20_check, simpleSteps8_11_21_check, simpleSteps8_11_22_check, simpleSteps8_11_23_check, simpleSteps8_11_24_check, simpleSteps8_11_25_check, simpleSteps8_11_26_check, simpleSteps8_11_27_check, simpleSteps8_11_28_check, simpleSteps8_11_29_check, simpleSteps8_11_30_check, simpleSteps8_11_31_check, simpleSteps8_11_32_check, simpleSteps8_11_33_check, simpleSteps8_11_34_check, simpleSteps8_11_35_check, simpleSteps8_11_36_check, simpleSteps8_11_37_check, simpleSteps8_11_38_check, simpleSteps8_11_39_check, simpleSteps8_11_40_check, simpleSteps8_11_41_check, simpleSteps8_11_42_check, simpleSteps8_11_43_check, simpleSteps8_11_44_check, simpleSteps8_11_45_check, simpleSteps8_11_46_check, simpleSteps8_11_47_check, Bool.and_self]

/-- Every edge added to every representative of the previous level has a certificate. -/
theorem simpleSteps8_11_cover : simpleSteps8_11.map (fun c => (c.src, c.u, c.w)) =
    (List.range simple8_10.length).flatMap (fun s =>
      (nonEdgesOf (simple8_10.getD s ⟨0, []⟩)).map fun p => (s, p.1, p.2)) := by
  decide +kernel

end SymPlGH.Paper.Census
