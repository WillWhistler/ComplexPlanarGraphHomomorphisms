module

public import SymPlGH.Paper.Census.Data.Simple8_12_0
public import SymPlGH.Paper.Census.Data.Simple8_12_1
public import SymPlGH.Paper.Census.Data.Simple8_12_2
public import SymPlGH.Paper.Census.Data.Simple8_12_3
public import SymPlGH.Paper.Census.Data.Simple8_12_4
public import SymPlGH.Paper.Census.Data.Simple8_12_5
public import SymPlGH.Paper.Census.Data.Simple8_12_6
public import SymPlGH.Paper.Census.Data.Simple8_12_7
public import SymPlGH.Paper.Census.Data.Simple8_12_8
public import SymPlGH.Paper.Census.Data.Simple8_12_9
public import SymPlGH.Paper.Census.Data.Simple8_12_10
public import SymPlGH.Paper.Census.Data.Simple8_12_11
public import SymPlGH.Paper.Census.Data.Simple8_12_12
public import SymPlGH.Paper.Census.Data.Simple8_12_13
public import SymPlGH.Paper.Census.Data.Simple8_12_14
public import SymPlGH.Paper.Census.Data.Simple8_12_15
public import SymPlGH.Paper.Census.Data.Simple8_12_16
public import SymPlGH.Paper.Census.Data.Simple8_12_17
public import SymPlGH.Paper.Census.Data.Simple8_12_18
public import SymPlGH.Paper.Census.Data.Simple8_12_19
public import SymPlGH.Paper.Census.Data.Simple8_12_20
public import SymPlGH.Paper.Census.Data.Simple8_12_21
public import SymPlGH.Paper.Census.Data.Simple8_12_22
public import SymPlGH.Paper.Census.Data.Simple8_12_23
public import SymPlGH.Paper.Census.Data.Simple8_12_24
public import SymPlGH.Paper.Census.Data.Simple8_12_25
public import SymPlGH.Paper.Census.Data.Simple8_12_26
public import SymPlGH.Paper.Census.Data.Simple8_12_27
public import SymPlGH.Paper.Census.Data.Simple8_12_28
public import SymPlGH.Paper.Census.Data.Simple8_12_29
public import SymPlGH.Paper.Census.Data.Simple8_12_30
public import SymPlGH.Paper.Census.Data.Simple8_12_31
public import SymPlGH.Paper.Census.Data.Simple8_12_32
public import SymPlGH.Paper.Census.Data.Simple8_12_33
public import SymPlGH.Paper.Census.Data.Simple8_12_34
public import SymPlGH.Paper.Census.Data.Simple8_12_35
public import SymPlGH.Paper.Census.Data.Simple8_12_36
public import SymPlGH.Paper.Census.Data.Simple8_12_37
public import SymPlGH.Paper.Census.Data.Simple8_12_38
public import SymPlGH.Paper.Census.Data.Simple8_12_39
public import SymPlGH.Paper.Census.Data.Simple8_12_40
public import SymPlGH.Paper.Census.Data.Simple8_12_41
public import SymPlGH.Paper.Census.Data.Simple8_12_42
public import SymPlGH.Paper.Census.Data.Simple8_12_43
public import SymPlGH.Paper.Census.Data.Simple8_12_44
public import SymPlGH.Paper.Census.Data.Simple8_12_45
public import SymPlGH.Paper.Census.Data.Simple8_12_46
public import SymPlGH.Paper.Census.Data.Simple8_12_47
public import SymPlGH.Paper.Census.Data.Simple8_12_48
public import SymPlGH.Paper.Census.Data.Simple8_12_49
public import SymPlGH.Paper.Census.Data.Simple8_12_50
public import SymPlGH.Paper.Census.Data.Simple8_12_51
public import SymPlGH.Paper.Census.Data.Simple8_12_52
public import SymPlGH.Paper.Census.Data.Simple8_12_53
public import SymPlGH.Paper.Census.Data.Simple8_12_54
public import SymPlGH.Paper.Census.Data.Simple8_12_55
public import SymPlGH.Paper.Census.Data.Simple8_12_56
public import SymPlGH.Paper.Census.Data.Simple8_12_57
public import SymPlGH.Paper.Census.Data.Simple8_12_58
public import SymPlGH.Paper.Census.Data.Simple8_12_59
public import SymPlGH.Paper.Census.Data.Simple8_12_60
public import SymPlGH.Paper.Census.Data.Simple8_12_61
public import SymPlGH.Paper.Census.Data.Simple8_12_62
public import SymPlGH.Paper.Census.Data.Simple8_12_63
public import SymPlGH.Paper.Census.Data.Simple8_12_64
public import SymPlGH.Paper.Census.Data.Simple8_12_65
public import SymPlGH.Paper.Census.Data.Simple8_12_66
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

def simpleSteps8_12 : List SimpleStepCert :=
  simpleSteps8_12_0 ++ simpleSteps8_12_1 ++ simpleSteps8_12_2 ++ simpleSteps8_12_3 ++ simpleSteps8_12_4 ++ simpleSteps8_12_5 ++ simpleSteps8_12_6 ++ simpleSteps8_12_7 ++ simpleSteps8_12_8 ++ simpleSteps8_12_9 ++ simpleSteps8_12_10 ++ simpleSteps8_12_11 ++ simpleSteps8_12_12 ++ simpleSteps8_12_13 ++ simpleSteps8_12_14 ++ simpleSteps8_12_15 ++ simpleSteps8_12_16 ++ simpleSteps8_12_17 ++ simpleSteps8_12_18 ++ simpleSteps8_12_19 ++ simpleSteps8_12_20 ++ simpleSteps8_12_21 ++ simpleSteps8_12_22 ++ simpleSteps8_12_23 ++ simpleSteps8_12_24 ++ simpleSteps8_12_25 ++ simpleSteps8_12_26 ++ simpleSteps8_12_27 ++ simpleSteps8_12_28 ++ simpleSteps8_12_29 ++ simpleSteps8_12_30 ++ simpleSteps8_12_31 ++ simpleSteps8_12_32 ++ simpleSteps8_12_33 ++ simpleSteps8_12_34 ++ simpleSteps8_12_35 ++ simpleSteps8_12_36 ++ simpleSteps8_12_37 ++ simpleSteps8_12_38 ++ simpleSteps8_12_39 ++ simpleSteps8_12_40 ++ simpleSteps8_12_41 ++ simpleSteps8_12_42 ++ simpleSteps8_12_43 ++ simpleSteps8_12_44 ++ simpleSteps8_12_45 ++ simpleSteps8_12_46 ++ simpleSteps8_12_47 ++ simpleSteps8_12_48 ++ simpleSteps8_12_49 ++ simpleSteps8_12_50 ++ simpleSteps8_12_51 ++ simpleSteps8_12_52 ++ simpleSteps8_12_53 ++ simpleSteps8_12_54 ++ simpleSteps8_12_55 ++ simpleSteps8_12_56 ++ simpleSteps8_12_57 ++ simpleSteps8_12_58 ++ simpleSteps8_12_59 ++ simpleSteps8_12_60 ++ simpleSteps8_12_61 ++ simpleSteps8_12_62 ++ simpleSteps8_12_63 ++ simpleSteps8_12_64 ++ simpleSteps8_12_65 ++ simpleSteps8_12_66

theorem simpleSteps8_12_check : simpleSteps8_12.all (SimpleStepCert.check simple8_11 simple8_12) = true := by
  simp only [simpleSteps8_12, List.all_append, simpleSteps8_12_0_check, simpleSteps8_12_1_check, simpleSteps8_12_2_check, simpleSteps8_12_3_check, simpleSteps8_12_4_check, simpleSteps8_12_5_check, simpleSteps8_12_6_check, simpleSteps8_12_7_check, simpleSteps8_12_8_check, simpleSteps8_12_9_check, simpleSteps8_12_10_check, simpleSteps8_12_11_check, simpleSteps8_12_12_check, simpleSteps8_12_13_check, simpleSteps8_12_14_check, simpleSteps8_12_15_check, simpleSteps8_12_16_check, simpleSteps8_12_17_check, simpleSteps8_12_18_check, simpleSteps8_12_19_check, simpleSteps8_12_20_check, simpleSteps8_12_21_check, simpleSteps8_12_22_check, simpleSteps8_12_23_check, simpleSteps8_12_24_check, simpleSteps8_12_25_check, simpleSteps8_12_26_check, simpleSteps8_12_27_check, simpleSteps8_12_28_check, simpleSteps8_12_29_check, simpleSteps8_12_30_check, simpleSteps8_12_31_check, simpleSteps8_12_32_check, simpleSteps8_12_33_check, simpleSteps8_12_34_check, simpleSteps8_12_35_check, simpleSteps8_12_36_check, simpleSteps8_12_37_check, simpleSteps8_12_38_check, simpleSteps8_12_39_check, simpleSteps8_12_40_check, simpleSteps8_12_41_check, simpleSteps8_12_42_check, simpleSteps8_12_43_check, simpleSteps8_12_44_check, simpleSteps8_12_45_check, simpleSteps8_12_46_check, simpleSteps8_12_47_check, simpleSteps8_12_48_check, simpleSteps8_12_49_check, simpleSteps8_12_50_check, simpleSteps8_12_51_check, simpleSteps8_12_52_check, simpleSteps8_12_53_check, simpleSteps8_12_54_check, simpleSteps8_12_55_check, simpleSteps8_12_56_check, simpleSteps8_12_57_check, simpleSteps8_12_58_check, simpleSteps8_12_59_check, simpleSteps8_12_60_check, simpleSteps8_12_61_check, simpleSteps8_12_62_check, simpleSteps8_12_63_check, simpleSteps8_12_64_check, simpleSteps8_12_65_check, simpleSteps8_12_66_check, Bool.and_self]

/-- Every edge added to every representative of the previous level has a certificate. -/
theorem simpleSteps8_12_cover : simpleSteps8_12.map (fun c => (c.src, c.u, c.w)) =
    (List.range simple8_11.length).flatMap (fun s =>
      (nonEdgesOf (simple8_11.getD s ⟨0, []⟩)).map fun p => (s, p.1, p.2)) := by
  decide +kernel

end SymPlGH.Paper.Census
