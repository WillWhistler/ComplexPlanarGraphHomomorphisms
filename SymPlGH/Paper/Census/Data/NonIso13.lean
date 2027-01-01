module

public import SymPlGH.Paper.Census.Data.NonIso13_0
public import SymPlGH.Paper.Census.Data.NonIso13_1
public import SymPlGH.Paper.Census.Data.NonIso13_2
public import SymPlGH.Paper.Census.Data.NonIso13_3
public import SymPlGH.Paper.Census.Data.NonIso13_4
public import SymPlGH.Paper.Census.Data.NonIso13_5
public import SymPlGH.Paper.Census.Data.NonIso13_6
public import SymPlGH.Paper.Census.Data.NonIso13_7
public import SymPlGH.Paper.Census.Data.NonIso13_8
public import SymPlGH.Paper.Census.Data.NonIso13_9
public import SymPlGH.Paper.Census.Data.NonIso13_10
public import SymPlGH.Paper.Census.Data.NonIso13_11
public import SymPlGH.Paper.Census.Data.NonIso13_12
public import SymPlGH.Paper.Census.Data.NonIso13_13
public import SymPlGH.Paper.Census.Data.NonIso13_14
public import SymPlGH.Paper.Census.Data.NonIso13_15
public import SymPlGH.Paper.Census.Data.NonIso13_16
public import SymPlGH.Paper.Census.Data.NonIso13_17
public import SymPlGH.Paper.Census.Data.NonIso13_18
public import SymPlGH.Paper.Census.Data.NonIso13_19
public import SymPlGH.Paper.Census.Data.NonIso13_20
public import SymPlGH.Paper.Census.Data.NonIso13_21
public import SymPlGH.Paper.Census.Data.NonIso13_22
public import SymPlGH.Paper.Census.Data.NonIso13_23
public import SymPlGH.Paper.Census.Data.NonIso13_24
public import SymPlGH.Paper.Census.Data.NonIso13_25
public import SymPlGH.Paper.Census.Data.NonIso13_26
public import SymPlGH.Paper.Census.Data.NonIso13_27
public import SymPlGH.Paper.Census.Data.NonIso13_28
public import SymPlGH.Paper.Census.Data.NonIso13_29
public import SymPlGH.Paper.Census.Data.NonIso13_30
public import SymPlGH.Paper.Census.Data.NonIso13_31
public import SymPlGH.Paper.Census.Data.NonIso13_32
public import SymPlGH.Paper.Census.Data.NonIso13_33
public import SymPlGH.Paper.Census.Data.NonIso13_34
public import SymPlGH.Paper.Census.Data.NonIso13_35
public import SymPlGH.Paper.Census.Data.NonIso13_36
public import SymPlGH.Paper.Census.Data.NonIso13_37
public import SymPlGH.Paper.Census.Data.NonIso13_38
public import SymPlGH.Paper.Census.Data.NonIso13_39
public import SymPlGH.Paper.Census.Data.NonIso13_40
public import SymPlGH.Paper.Census.Data.NonIso13_41
public import SymPlGH.Paper.Census.Data.NonIso13_42
public import SymPlGH.Paper.Census.Data.NonIso13_43
public import SymPlGH.Paper.Census.Data.NonIso13_44
public import SymPlGH.Paper.Census.Data.NonIso13_45
public import SymPlGH.Paper.Census.Data.NonIso13_46
public import SymPlGH.Paper.Census.Data.NonIso13_47
public import SymPlGH.Paper.Census.Data.NonIso13_48
public import SymPlGH.Paper.Census.Data.NonIso13_49
public import SymPlGH.Paper.Census.Data.NonIso13_50
public import SymPlGH.Paper.Census.Data.NonIso13_51
public import SymPlGH.Paper.Census.Data.NonIso13_52
public import SymPlGH.Paper.Census.Data.NonIso13_53
public import SymPlGH.Paper.Census.Data.NonIso13_54
public import SymPlGH.Paper.Census.Data.NonIso13_55
public import SymPlGH.Paper.Census.Data.NonIso13_56
public import SymPlGH.Paper.Census.Data.NonIso13_57
public import SymPlGH.Paper.Census.Data.NonIso13_58
public import SymPlGH.Paper.Census.Data.NonIso13_59
public import SymPlGH.Paper.Census.Data.NonIso13_60
public import SymPlGH.Paper.Census.Data.NonIso13_61
public import SymPlGH.Paper.Census.Data.NonIso13_62
public import SymPlGH.Paper.Census.Data.NonIso13_63
public import SymPlGH.Paper.Census.Data.NonIso13_64
public import SymPlGH.Paper.Census.Data.NonIso13_65
public import SymPlGH.Paper.Census.Data.NonIso13_66
public import SymPlGH.Paper.Census.Data.NonIso13_67
public import SymPlGH.Paper.Census.Data.NonIso13_68
public import SymPlGH.Paper.Census.Data.NonIso13_69
public import SymPlGH.Paper.Census.Data.NonIso13_70
public import SymPlGH.Paper.Census.Data.NonIso13_71
public import SymPlGH.Paper.Census.Data.NonIso13_72
public import SymPlGH.Paper.Census.Data.NonIso13_73
public import SymPlGH.Paper.Census.Data.NonIso13_74
public import SymPlGH.Paper.Census.Data.NonIso13_75
public import SymPlGH.Paper.Census.Data.NonIso13_76
public import SymPlGH.Paper.Census.Data.NonIso13_77
public import SymPlGH.Paper.Census.Data.NonIso13_78
public import SymPlGH.Paper.Census.Data.NonIso13_79
public import SymPlGH.Paper.Census.Data.NonIso13_80
public import SymPlGH.Paper.Census.Data.NonIso13_81
public import SymPlGH.Paper.Census.Data.NonIso13_82
public import SymPlGH.Paper.Census.Data.NonIso13_83
public import SymPlGH.Paper.Census.Data.NonIso13_84
public import SymPlGH.Paper.Census.Data.NonIso13_85
public import SymPlGH.Paper.Census.Data.NonIso13_86
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement

theorem level13_length : level13.length = 4325 := by
  decide +kernel

/-- Consecutive representatives with 13 edge occurrences increase. -/
theorem level13_adjacent : ∀ i, i + 1 < level13.length →
    lexLt (level13.getD i dflt) (level13.getD (i + 1) dflt) = true := by
  intro i hi
  rw [level13_length] at hi
  rcases (show (0 ≤ i ∧ i < 50) ∨ (50 ≤ i ∧ i < 100) ∨ (100 ≤ i ∧ i < 150) ∨ (150 ≤ i ∧ i < 200) ∨ (200 ≤ i ∧ i < 250) ∨ (250 ≤ i ∧ i < 300) ∨ (300 ≤ i ∧ i < 350) ∨ (350 ≤ i ∧ i < 400) ∨ (400 ≤ i ∧ i < 450) ∨ (450 ≤ i ∧ i < 500) ∨ (500 ≤ i ∧ i < 550) ∨ (550 ≤ i ∧ i < 600) ∨ (600 ≤ i ∧ i < 650) ∨ (650 ≤ i ∧ i < 700) ∨ (700 ≤ i ∧ i < 750) ∨ (750 ≤ i ∧ i < 800) ∨ (800 ≤ i ∧ i < 850) ∨ (850 ≤ i ∧ i < 900) ∨ (900 ≤ i ∧ i < 950) ∨ (950 ≤ i ∧ i < 1000) ∨ (1000 ≤ i ∧ i < 1050) ∨ (1050 ≤ i ∧ i < 1100) ∨ (1100 ≤ i ∧ i < 1150) ∨ (1150 ≤ i ∧ i < 1200) ∨ (1200 ≤ i ∧ i < 1250) ∨ (1250 ≤ i ∧ i < 1300) ∨ (1300 ≤ i ∧ i < 1350) ∨ (1350 ≤ i ∧ i < 1400) ∨ (1400 ≤ i ∧ i < 1450) ∨ (1450 ≤ i ∧ i < 1500) ∨ (1500 ≤ i ∧ i < 1550) ∨ (1550 ≤ i ∧ i < 1600) ∨ (1600 ≤ i ∧ i < 1650) ∨ (1650 ≤ i ∧ i < 1700) ∨ (1700 ≤ i ∧ i < 1750) ∨ (1750 ≤ i ∧ i < 1800) ∨ (1800 ≤ i ∧ i < 1850) ∨ (1850 ≤ i ∧ i < 1900) ∨ (1900 ≤ i ∧ i < 1950) ∨ (1950 ≤ i ∧ i < 2000) ∨ (2000 ≤ i ∧ i < 2050) ∨ (2050 ≤ i ∧ i < 2100) ∨ (2100 ≤ i ∧ i < 2150) ∨ (2150 ≤ i ∧ i < 2200) ∨ (2200 ≤ i ∧ i < 2250) ∨ (2250 ≤ i ∧ i < 2300) ∨ (2300 ≤ i ∧ i < 2350) ∨ (2350 ≤ i ∧ i < 2400) ∨ (2400 ≤ i ∧ i < 2450) ∨ (2450 ≤ i ∧ i < 2500) ∨ (2500 ≤ i ∧ i < 2550) ∨ (2550 ≤ i ∧ i < 2600) ∨ (2600 ≤ i ∧ i < 2650) ∨ (2650 ≤ i ∧ i < 2700) ∨ (2700 ≤ i ∧ i < 2750) ∨ (2750 ≤ i ∧ i < 2800) ∨ (2800 ≤ i ∧ i < 2850) ∨ (2850 ≤ i ∧ i < 2900) ∨ (2900 ≤ i ∧ i < 2950) ∨ (2950 ≤ i ∧ i < 3000) ∨ (3000 ≤ i ∧ i < 3050) ∨ (3050 ≤ i ∧ i < 3100) ∨ (3100 ≤ i ∧ i < 3150) ∨ (3150 ≤ i ∧ i < 3200) ∨ (3200 ≤ i ∧ i < 3250) ∨ (3250 ≤ i ∧ i < 3300) ∨ (3300 ≤ i ∧ i < 3350) ∨ (3350 ≤ i ∧ i < 3400) ∨ (3400 ≤ i ∧ i < 3450) ∨ (3450 ≤ i ∧ i < 3500) ∨ (3500 ≤ i ∧ i < 3550) ∨ (3550 ≤ i ∧ i < 3600) ∨ (3600 ≤ i ∧ i < 3650) ∨ (3650 ≤ i ∧ i < 3700) ∨ (3700 ≤ i ∧ i < 3750) ∨ (3750 ≤ i ∧ i < 3800) ∨ (3800 ≤ i ∧ i < 3850) ∨ (3850 ≤ i ∧ i < 3900) ∨ (3900 ≤ i ∧ i < 3950) ∨ (3950 ≤ i ∧ i < 4000) ∨ (4000 ≤ i ∧ i < 4050) ∨ (4050 ≤ i ∧ i < 4100) ∨ (4100 ≤ i ∧ i < 4150) ∨ (4150 ≤ i ∧ i < 4200) ∨ (4200 ≤ i ∧ i < 4250) ∨ (4250 ≤ i ∧ i < 4300) ∨ (4300 ≤ i ∧ i < 4324) by omega) with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  exacts [adjacent_of_cover _ 0 50 nonIso13_0 i h₁ h₂, adjacent_of_cover _ 50 100 nonIso13_1 i h₁ h₂, adjacent_of_cover _ 100 150 nonIso13_2 i h₁ h₂, adjacent_of_cover _ 150 200 nonIso13_3 i h₁ h₂, adjacent_of_cover _ 200 250 nonIso13_4 i h₁ h₂, adjacent_of_cover _ 250 300 nonIso13_5 i h₁ h₂, adjacent_of_cover _ 300 350 nonIso13_6 i h₁ h₂, adjacent_of_cover _ 350 400 nonIso13_7 i h₁ h₂, adjacent_of_cover _ 400 450 nonIso13_8 i h₁ h₂, adjacent_of_cover _ 450 500 nonIso13_9 i h₁ h₂, adjacent_of_cover _ 500 550 nonIso13_10 i h₁ h₂, adjacent_of_cover _ 550 600 nonIso13_11 i h₁ h₂, adjacent_of_cover _ 600 650 nonIso13_12 i h₁ h₂, adjacent_of_cover _ 650 700 nonIso13_13 i h₁ h₂, adjacent_of_cover _ 700 750 nonIso13_14 i h₁ h₂, adjacent_of_cover _ 750 800 nonIso13_15 i h₁ h₂, adjacent_of_cover _ 800 850 nonIso13_16 i h₁ h₂, adjacent_of_cover _ 850 900 nonIso13_17 i h₁ h₂, adjacent_of_cover _ 900 950 nonIso13_18 i h₁ h₂, adjacent_of_cover _ 950 1000 nonIso13_19 i h₁ h₂, adjacent_of_cover _ 1000 1050 nonIso13_20 i h₁ h₂, adjacent_of_cover _ 1050 1100 nonIso13_21 i h₁ h₂, adjacent_of_cover _ 1100 1150 nonIso13_22 i h₁ h₂, adjacent_of_cover _ 1150 1200 nonIso13_23 i h₁ h₂, adjacent_of_cover _ 1200 1250 nonIso13_24 i h₁ h₂, adjacent_of_cover _ 1250 1300 nonIso13_25 i h₁ h₂, adjacent_of_cover _ 1300 1350 nonIso13_26 i h₁ h₂, adjacent_of_cover _ 1350 1400 nonIso13_27 i h₁ h₂, adjacent_of_cover _ 1400 1450 nonIso13_28 i h₁ h₂, adjacent_of_cover _ 1450 1500 nonIso13_29 i h₁ h₂, adjacent_of_cover _ 1500 1550 nonIso13_30 i h₁ h₂, adjacent_of_cover _ 1550 1600 nonIso13_31 i h₁ h₂, adjacent_of_cover _ 1600 1650 nonIso13_32 i h₁ h₂, adjacent_of_cover _ 1650 1700 nonIso13_33 i h₁ h₂, adjacent_of_cover _ 1700 1750 nonIso13_34 i h₁ h₂, adjacent_of_cover _ 1750 1800 nonIso13_35 i h₁ h₂, adjacent_of_cover _ 1800 1850 nonIso13_36 i h₁ h₂, adjacent_of_cover _ 1850 1900 nonIso13_37 i h₁ h₂, adjacent_of_cover _ 1900 1950 nonIso13_38 i h₁ h₂, adjacent_of_cover _ 1950 2000 nonIso13_39 i h₁ h₂, adjacent_of_cover _ 2000 2050 nonIso13_40 i h₁ h₂, adjacent_of_cover _ 2050 2100 nonIso13_41 i h₁ h₂, adjacent_of_cover _ 2100 2150 nonIso13_42 i h₁ h₂, adjacent_of_cover _ 2150 2200 nonIso13_43 i h₁ h₂, adjacent_of_cover _ 2200 2250 nonIso13_44 i h₁ h₂, adjacent_of_cover _ 2250 2300 nonIso13_45 i h₁ h₂, adjacent_of_cover _ 2300 2350 nonIso13_46 i h₁ h₂, adjacent_of_cover _ 2350 2400 nonIso13_47 i h₁ h₂, adjacent_of_cover _ 2400 2450 nonIso13_48 i h₁ h₂, adjacent_of_cover _ 2450 2500 nonIso13_49 i h₁ h₂, adjacent_of_cover _ 2500 2550 nonIso13_50 i h₁ h₂, adjacent_of_cover _ 2550 2600 nonIso13_51 i h₁ h₂, adjacent_of_cover _ 2600 2650 nonIso13_52 i h₁ h₂, adjacent_of_cover _ 2650 2700 nonIso13_53 i h₁ h₂, adjacent_of_cover _ 2700 2750 nonIso13_54 i h₁ h₂, adjacent_of_cover _ 2750 2800 nonIso13_55 i h₁ h₂, adjacent_of_cover _ 2800 2850 nonIso13_56 i h₁ h₂, adjacent_of_cover _ 2850 2900 nonIso13_57 i h₁ h₂, adjacent_of_cover _ 2900 2950 nonIso13_58 i h₁ h₂, adjacent_of_cover _ 2950 3000 nonIso13_59 i h₁ h₂, adjacent_of_cover _ 3000 3050 nonIso13_60 i h₁ h₂, adjacent_of_cover _ 3050 3100 nonIso13_61 i h₁ h₂, adjacent_of_cover _ 3100 3150 nonIso13_62 i h₁ h₂, adjacent_of_cover _ 3150 3200 nonIso13_63 i h₁ h₂, adjacent_of_cover _ 3200 3250 nonIso13_64 i h₁ h₂, adjacent_of_cover _ 3250 3300 nonIso13_65 i h₁ h₂, adjacent_of_cover _ 3300 3350 nonIso13_66 i h₁ h₂, adjacent_of_cover _ 3350 3400 nonIso13_67 i h₁ h₂, adjacent_of_cover _ 3400 3450 nonIso13_68 i h₁ h₂, adjacent_of_cover _ 3450 3500 nonIso13_69 i h₁ h₂, adjacent_of_cover _ 3500 3550 nonIso13_70 i h₁ h₂, adjacent_of_cover _ 3550 3600 nonIso13_71 i h₁ h₂, adjacent_of_cover _ 3600 3650 nonIso13_72 i h₁ h₂, adjacent_of_cover _ 3650 3700 nonIso13_73 i h₁ h₂, adjacent_of_cover _ 3700 3750 nonIso13_74 i h₁ h₂, adjacent_of_cover _ 3750 3800 nonIso13_75 i h₁ h₂, adjacent_of_cover _ 3800 3850 nonIso13_76 i h₁ h₂, adjacent_of_cover _ 3850 3900 nonIso13_77 i h₁ h₂, adjacent_of_cover _ 3900 3950 nonIso13_78 i h₁ h₂, adjacent_of_cover _ 3950 4000 nonIso13_79 i h₁ h₂, adjacent_of_cover _ 4000 4050 nonIso13_80 i h₁ h₂, adjacent_of_cover _ 4050 4100 nonIso13_81 i h₁ h₂, adjacent_of_cover _ 4100 4150 nonIso13_82 i h₁ h₂, adjacent_of_cover _ 4150 4200 nonIso13_83 i h₁ h₂, adjacent_of_cover _ 4200 4250 nonIso13_84 i h₁ h₂, adjacent_of_cover _ 4250 4300 nonIso13_85 i h₁ h₂, adjacent_of_cover _ 4300 4324 nonIso13_86 i h₁ h₂]

end SymPlGH.Paper.Census
