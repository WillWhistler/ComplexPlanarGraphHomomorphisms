module

public import SymPlGH.Paper.Census.Data.Steps13_0
public import SymPlGH.Paper.Census.Data.Steps13_1
public import SymPlGH.Paper.Census.Data.Steps13_2
public import SymPlGH.Paper.Census.Data.Steps13_3
public import SymPlGH.Paper.Census.Data.Steps13_4
public import SymPlGH.Paper.Census.Data.Steps13_5
public import SymPlGH.Paper.Census.Data.Steps13_6
public import SymPlGH.Paper.Census.Data.Steps13_7
public import SymPlGH.Paper.Census.Data.Steps13_8
public import SymPlGH.Paper.Census.Data.Steps13_9
public import SymPlGH.Paper.Census.Data.Steps13_10
public import SymPlGH.Paper.Census.Data.Steps13_11
public import SymPlGH.Paper.Census.Data.Steps13_12
public import SymPlGH.Paper.Census.Data.Steps13_13
public import SymPlGH.Paper.Census.Data.Steps13_14
public import SymPlGH.Paper.Census.Data.Steps13_15
public import SymPlGH.Paper.Census.Data.Steps13_16
public import SymPlGH.Paper.Census.Data.Steps13_17
public import SymPlGH.Paper.Census.Data.Steps13_18
public import SymPlGH.Paper.Census.Data.Steps13_19
public import SymPlGH.Paper.Census.Data.Steps13_20
public import SymPlGH.Paper.Census.Data.Steps13_21
public import SymPlGH.Paper.Census.Data.Steps13_22
public import SymPlGH.Paper.Census.Data.Steps13_23
public import SymPlGH.Paper.Census.Data.Steps13_24
public import SymPlGH.Paper.Census.Data.Steps13_25
public import SymPlGH.Paper.Census.Data.Steps13_26
public import SymPlGH.Paper.Census.Data.Steps13_27
public import SymPlGH.Paper.Census.Data.Steps13_28
public import SymPlGH.Paper.Census.Data.Steps13_29
public import SymPlGH.Paper.Census.Data.Steps13_30
public import SymPlGH.Paper.Census.Data.Steps13_31
public import SymPlGH.Paper.Census.Data.Steps13_32
public import SymPlGH.Paper.Census.Data.Steps13_33
public import SymPlGH.Paper.Census.Data.Steps13_34
public import SymPlGH.Paper.Census.Data.Steps13_35
public import SymPlGH.Paper.Census.Data.Steps13_36
public import SymPlGH.Paper.Census.Data.Steps13_37
public import SymPlGH.Paper.Census.Data.Steps13_38
public import SymPlGH.Paper.Census.Data.Steps13_39
public import SymPlGH.Paper.Census.Data.Steps13_40
public import SymPlGH.Paper.Census.Data.Steps13_41
public import SymPlGH.Paper.Census.Data.Steps13_42
public import SymPlGH.Paper.Census.Data.Steps13_43
public import SymPlGH.Paper.Census.Data.Steps13_44
public import SymPlGH.Paper.Census.Data.Steps13_45
public import SymPlGH.Paper.Census.Data.Steps13_46
public import SymPlGH.Paper.Census.Data.Steps13_47
public import SymPlGH.Paper.Census.Data.Steps13_48
public import SymPlGH.Paper.Census.Data.Steps13_49
public import SymPlGH.Paper.Census.Data.Steps13_50
public import SymPlGH.Paper.Census.Data.Steps13_51
public import SymPlGH.Paper.Census.Data.Steps13_52
public import SymPlGH.Paper.Census.Data.Steps13_53
public import SymPlGH.Paper.Census.Data.Steps13_54
public import SymPlGH.Paper.Census.Data.Steps13_55
public import SymPlGH.Paper.Census.Data.Steps13_56
public import SymPlGH.Paper.Census.Data.Steps13_57
public import SymPlGH.Paper.Census.Data.Steps13_58
public import SymPlGH.Paper.Census.Data.Steps13_59
public import SymPlGH.Paper.Census.Data.Steps13_60
public import SymPlGH.Paper.Census.Data.Steps13_61
public import SymPlGH.Paper.Census.Data.Steps13_62
public import SymPlGH.Paper.Census.Data.Steps13_63
public import SymPlGH.Paper.Census.Data.Steps13_64
public import SymPlGH.Paper.Census.Data.Steps13_65
public import SymPlGH.Paper.Census.Data.Steps13_66
public import SymPlGH.Paper.Census.Data.Steps13_67
public import SymPlGH.Paper.Census.Data.Steps13_68
public import SymPlGH.Paper.Census.Data.Steps13_69
public import SymPlGH.Paper.Census.Data.Steps13_70
public import SymPlGH.Paper.Census.Data.Steps13_71
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

/-- The step certificates into the level with 13 edge occurrences. -/
def steps13 : List StepCert :=
  steps13_0 ++ steps13_1 ++ steps13_2 ++ steps13_3 ++ steps13_4 ++ steps13_5 ++ steps13_6 ++ steps13_7 ++ steps13_8 ++ steps13_9 ++ steps13_10 ++ steps13_11 ++ steps13_12 ++ steps13_13 ++ steps13_14 ++ steps13_15 ++ steps13_16 ++ steps13_17 ++ steps13_18 ++ steps13_19 ++ steps13_20 ++ steps13_21 ++ steps13_22 ++ steps13_23 ++ steps13_24 ++ steps13_25 ++ steps13_26 ++ steps13_27 ++ steps13_28 ++ steps13_29 ++ steps13_30 ++ steps13_31 ++ steps13_32 ++ steps13_33 ++ steps13_34 ++ steps13_35 ++ steps13_36 ++ steps13_37 ++ steps13_38 ++ steps13_39 ++ steps13_40 ++ steps13_41 ++ steps13_42 ++ steps13_43 ++ steps13_44 ++ steps13_45 ++ steps13_46 ++ steps13_47 ++ steps13_48 ++ steps13_49 ++ steps13_50 ++ steps13_51 ++ steps13_52 ++ steps13_53 ++ steps13_54 ++ steps13_55 ++ steps13_56 ++ steps13_57 ++ steps13_58 ++ steps13_59 ++ steps13_60 ++ steps13_61 ++ steps13_62 ++ steps13_63 ++ steps13_64 ++ steps13_65 ++ steps13_66 ++ steps13_67 ++ steps13_68 ++ steps13_69 ++ steps13_70 ++ steps13_71

theorem steps13_check : steps13.all (StepCert.check level12 level13) = true := by
  simp only [steps13, List.all_append, steps13_0_check, steps13_1_check, steps13_2_check, steps13_3_check, steps13_4_check, steps13_5_check, steps13_6_check, steps13_7_check, steps13_8_check, steps13_9_check, steps13_10_check, steps13_11_check, steps13_12_check, steps13_13_check, steps13_14_check, steps13_15_check, steps13_16_check, steps13_17_check, steps13_18_check, steps13_19_check, steps13_20_check, steps13_21_check, steps13_22_check, steps13_23_check, steps13_24_check, steps13_25_check, steps13_26_check, steps13_27_check, steps13_28_check, steps13_29_check, steps13_30_check, steps13_31_check, steps13_32_check, steps13_33_check, steps13_34_check, steps13_35_check, steps13_36_check, steps13_37_check, steps13_38_check, steps13_39_check, steps13_40_check, steps13_41_check, steps13_42_check, steps13_43_check, steps13_44_check, steps13_45_check, steps13_46_check, steps13_47_check, steps13_48_check, steps13_49_check, steps13_50_check, steps13_51_check, steps13_52_check, steps13_53_check, steps13_54_check, steps13_55_check, steps13_56_check, steps13_57_check, steps13_58_check, steps13_59_check, steps13_60_check, steps13_61_check, steps13_62_check, steps13_63_check, steps13_64_check, steps13_65_check, steps13_66_check, steps13_67_check, steps13_68_check, steps13_69_check, steps13_70_check, steps13_71_check, Bool.and_self]

/-- Every operation on every representative of the previous level has a certificate. -/
theorem steps13_cover : steps13.map (fun c => (c.src, c.op)) =
    (List.range level12.length).flatMap (fun s => (opsOf (level12.getD s ⟨0, []⟩)).map (s, ·)) := by
  decide +kernel

end SymPlGH.Paper.Census
