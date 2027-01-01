module

public import SymPlGH.Paper.Census.Data.Props12_0
public import SymPlGH.Paper.Census.Data.Props12_1
public import SymPlGH.Paper.Census.Data.Props12_2
public import SymPlGH.Paper.Census.Data.Props12_3
public import SymPlGH.Paper.Census.Data.Props12_4
public import SymPlGH.Paper.Census.Data.Props12_5
public import SymPlGH.Paper.Census.Data.Props12_6
public import SymPlGH.Paper.Census.Data.Props12_7
public import SymPlGH.Paper.Census.Data.Props12_8
public import SymPlGH.Paper.Census.Data.Props12_9
public import SymPlGH.Paper.Census.Data.Props12_10
public import SymPlGH.Paper.Census.Data.Props12_11
public import SymPlGH.Paper.Census.Data.Props12_12
public import SymPlGH.Paper.Census.Data.Props12_13
public import SymPlGH.Paper.Census.Data.Props12_14
public import SymPlGH.Paper.Census.Data.Props12_15
public import SymPlGH.Paper.Census.Data.Props12_16
public import SymPlGH.Paper.Census.Data.Props12_17
public import SymPlGH.Paper.Census.Data.Props12_18
public import SymPlGH.Paper.Census.Data.Props12_19
public import SymPlGH.Paper.Census.Data.Props12_20
public import SymPlGH.Paper.Census.Data.Props12_21
public import SymPlGH.Paper.Census.Data.Props12_22
public import SymPlGH.Paper.Census.Data.Props12_23
public import SymPlGH.Paper.Census.Data.Props12_24
public import SymPlGH.Paper.Census.Data.Props12_25
public import SymPlGH.Paper.Census.Data.Props12_26
public import SymPlGH.Paper.Census.Data.Props12_27
public import SymPlGH.Paper.Census.Data.Props12_28
public import SymPlGH.Paper.Census.Data.Props12_29
public import SymPlGH.Paper.Census.Data.Props12_30
public import SymPlGH.Paper.Census.Data.Props12_31
public import SymPlGH.Paper.Census.Data.Props12_32
public import SymPlGH.Paper.Census.Data.Props12_33
public import SymPlGH.Paper.Census.Data.Props12_34
public import SymPlGH.Paper.Census.Data.Props12_35
public import SymPlGH.Paper.Census.Data.Props12_36
public import SymPlGH.Paper.Census.Data.Props12_37
public import SymPlGH.Paper.Census.Data.Props12_38
public import SymPlGH.Paper.Census.Data.Props12_39
public import SymPlGH.Paper.Census.Data.Props12_40
public import SymPlGH.Paper.Census.Data.Props12_41
public import SymPlGH.Paper.Census.Data.Props12_42
public import SymPlGH.Paper.Census.Data.Props12_43
public import SymPlGH.Paper.Census.Data.Props12_44
public import SymPlGH.Paper.Census.Data.Props12_45
public import SymPlGH.Paper.Census.Data.Props12_46
public import SymPlGH.Paper.Census.Data.NonIso12

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement

theorem props12_all : ∀ i < level12.length, (graphEndpointDecision (level12.getD i dflt) && connCheck (level12.getD i dflt) &&
    !graphPlanarDecision (level12.getD i dflt)) = true := by
  intro i hi
  rw [level12_length] at hi
  rcases (show (0 ≤ i ∧ i < 10) ∨ (10 ≤ i ∧ i < 20) ∨ (20 ≤ i ∧ i < 30) ∨ (30 ≤ i ∧ i < 40) ∨ (40 ≤ i ∧ i < 50) ∨ (50 ≤ i ∧ i < 60) ∨ (60 ≤ i ∧ i < 70) ∨ (70 ≤ i ∧ i < 80) ∨ (80 ≤ i ∧ i < 90) ∨ (90 ≤ i ∧ i < 100) ∨ (100 ≤ i ∧ i < 110) ∨ (110 ≤ i ∧ i < 120) ∨ (120 ≤ i ∧ i < 130) ∨ (130 ≤ i ∧ i < 140) ∨ (140 ≤ i ∧ i < 150) ∨ (150 ≤ i ∧ i < 160) ∨ (160 ≤ i ∧ i < 170) ∨ (170 ≤ i ∧ i < 180) ∨ (180 ≤ i ∧ i < 190) ∨ (190 ≤ i ∧ i < 200) ∨ (200 ≤ i ∧ i < 210) ∨ (210 ≤ i ∧ i < 220) ∨ (220 ≤ i ∧ i < 230) ∨ (230 ≤ i ∧ i < 240) ∨ (240 ≤ i ∧ i < 250) ∨ (250 ≤ i ∧ i < 260) ∨ (260 ≤ i ∧ i < 270) ∨ (270 ≤ i ∧ i < 280) ∨ (280 ≤ i ∧ i < 290) ∨ (290 ≤ i ∧ i < 300) ∨ (300 ≤ i ∧ i < 310) ∨ (310 ≤ i ∧ i < 320) ∨ (320 ≤ i ∧ i < 330) ∨ (330 ≤ i ∧ i < 340) ∨ (340 ≤ i ∧ i < 350) ∨ (350 ≤ i ∧ i < 360) ∨ (360 ≤ i ∧ i < 370) ∨ (370 ≤ i ∧ i < 380) ∨ (380 ≤ i ∧ i < 390) ∨ (390 ≤ i ∧ i < 400) ∨ (400 ≤ i ∧ i < 410) ∨ (410 ≤ i ∧ i < 420) ∨ (420 ≤ i ∧ i < 430) ∨ (430 ≤ i ∧ i < 440) ∨ (440 ≤ i ∧ i < 450) ∨ (450 ≤ i ∧ i < 460) ∨ (460 ≤ i ∧ i < 462) by omega) with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  exacts [props12_chunk0 i (List.mem_range'_1.mpr ⟨h₁, by omega⟩), props12_chunk1 i (List.mem_range'_1.mpr ⟨h₁, by omega⟩), props12_chunk2 i (List.mem_range'_1.mpr ⟨h₁, by omega⟩), props12_chunk3 i (List.mem_range'_1.mpr ⟨h₁, by omega⟩), props12_chunk4 i (List.mem_range'_1.mpr ⟨h₁, by omega⟩), props12_chunk5 i (List.mem_range'_1.mpr ⟨h₁, by omega⟩), props12_chunk6 i (List.mem_range'_1.mpr ⟨h₁, by omega⟩), props12_chunk7 i (List.mem_range'_1.mpr ⟨h₁, by omega⟩), props12_chunk8 i (List.mem_range'_1.mpr ⟨h₁, by omega⟩), props12_chunk9 i (List.mem_range'_1.mpr ⟨h₁, by omega⟩), props12_chunk10 i (List.mem_range'_1.mpr ⟨h₁, by omega⟩), props12_chunk11 i (List.mem_range'_1.mpr ⟨h₁, by omega⟩), props12_chunk12 i (List.mem_range'_1.mpr ⟨h₁, by omega⟩), props12_chunk13 i (List.mem_range'_1.mpr ⟨h₁, by omega⟩), props12_chunk14 i (List.mem_range'_1.mpr ⟨h₁, by omega⟩), props12_chunk15 i (List.mem_range'_1.mpr ⟨h₁, by omega⟩), props12_chunk16 i (List.mem_range'_1.mpr ⟨h₁, by omega⟩), props12_chunk17 i (List.mem_range'_1.mpr ⟨h₁, by omega⟩), props12_chunk18 i (List.mem_range'_1.mpr ⟨h₁, by omega⟩), props12_chunk19 i (List.mem_range'_1.mpr ⟨h₁, by omega⟩), props12_chunk20 i (List.mem_range'_1.mpr ⟨h₁, by omega⟩), props12_chunk21 i (List.mem_range'_1.mpr ⟨h₁, by omega⟩), props12_chunk22 i (List.mem_range'_1.mpr ⟨h₁, by omega⟩), props12_chunk23 i (List.mem_range'_1.mpr ⟨h₁, by omega⟩), props12_chunk24 i (List.mem_range'_1.mpr ⟨h₁, by omega⟩), props12_chunk25 i (List.mem_range'_1.mpr ⟨h₁, by omega⟩), props12_chunk26 i (List.mem_range'_1.mpr ⟨h₁, by omega⟩), props12_chunk27 i (List.mem_range'_1.mpr ⟨h₁, by omega⟩), props12_chunk28 i (List.mem_range'_1.mpr ⟨h₁, by omega⟩), props12_chunk29 i (List.mem_range'_1.mpr ⟨h₁, by omega⟩), props12_chunk30 i (List.mem_range'_1.mpr ⟨h₁, by omega⟩), props12_chunk31 i (List.mem_range'_1.mpr ⟨h₁, by omega⟩), props12_chunk32 i (List.mem_range'_1.mpr ⟨h₁, by omega⟩), props12_chunk33 i (List.mem_range'_1.mpr ⟨h₁, by omega⟩), props12_chunk34 i (List.mem_range'_1.mpr ⟨h₁, by omega⟩), props12_chunk35 i (List.mem_range'_1.mpr ⟨h₁, by omega⟩), props12_chunk36 i (List.mem_range'_1.mpr ⟨h₁, by omega⟩), props12_chunk37 i (List.mem_range'_1.mpr ⟨h₁, by omega⟩), props12_chunk38 i (List.mem_range'_1.mpr ⟨h₁, by omega⟩), props12_chunk39 i (List.mem_range'_1.mpr ⟨h₁, by omega⟩), props12_chunk40 i (List.mem_range'_1.mpr ⟨h₁, by omega⟩), props12_chunk41 i (List.mem_range'_1.mpr ⟨h₁, by omega⟩), props12_chunk42 i (List.mem_range'_1.mpr ⟨h₁, by omega⟩), props12_chunk43 i (List.mem_range'_1.mpr ⟨h₁, by omega⟩), props12_chunk44 i (List.mem_range'_1.mpr ⟨h₁, by omega⟩), props12_chunk45 i (List.mem_range'_1.mpr ⟨h₁, by omega⟩), props12_chunk46 i (List.mem_range'_1.mpr ⟨h₁, by omega⟩)]

end SymPlGH.Paper.Census
