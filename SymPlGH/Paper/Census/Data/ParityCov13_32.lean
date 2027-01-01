module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_800 : 800 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 800 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_11.getD 57 ⟨0, .loop 0, 0, []⟩, steps13_sub11 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_801 : 801 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 801 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_802 : 802 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 802 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_803 : 803 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 803 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_42.getD 169 ⟨0, .loop 0, 0, []⟩, steps13_sub42 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_804 : 804 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 804 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_8.getD 201 ⟨0, .loop 0, 0, []⟩, steps13_sub8 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_805 : 805 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 805 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_25.getD 207 ⟨0, .loop 0, 0, []⟩, steps13_sub25 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_806 : 806 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 806 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_49.getD 2 ⟨0, .loop 0, 0, []⟩, steps13_sub49 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_807 : 807 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 807 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_808 : 808 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 808 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_9.getD 99 ⟨0, .loop 0, 0, []⟩, steps13_sub9 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_809 : 809 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 809 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_41.getD 228 ⟨0, .loop 0, 0, []⟩, steps13_sub41 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_810 : 810 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 810 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_16.getD 165 ⟨0, .loop 0, 0, []⟩, steps13_sub16 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_811 : 811 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 811 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_812 : 812 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 812 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_15.getD 214 ⟨0, .loop 0, 0, []⟩, steps13_sub15 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_813 : 813 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 813 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_31.getD 76 ⟨0, .loop 0, 0, []⟩, steps13_sub31 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_814 : 814 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 814 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_26.getD 64 ⟨0, .loop 0, 0, []⟩, steps13_sub26 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_815 : 815 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 815 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_64.getD 37 ⟨0, .loop 0, 0, []⟩, steps13_sub64 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_816 : 816 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 816 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_52.getD 102 ⟨0, .loop 0, 0, []⟩, steps13_sub52 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_817 : 817 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 817 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_32.getD 106 ⟨0, .loop 0, 0, []⟩, steps13_sub32 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_818 : 818 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 818 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_4.getD 56 ⟨0, .loop 0, 0, []⟩, steps13_sub4 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_819 : 819 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 819 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_34.getD 174 ⟨0, .loop 0, 0, []⟩, steps13_sub34 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_820 : 820 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 820 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_63.getD 133 ⟨0, .loop 0, 0, []⟩, steps13_sub63 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_821 : 821 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 821 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_14.getD 127 ⟨0, .loop 0, 0, []⟩, steps13_sub14 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_822 : 822 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 822 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_57.getD 81 ⟨0, .loop 0, 0, []⟩, steps13_sub57 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_823 : 823 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 823 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_20.getD 197 ⟨0, .loop 0, 0, []⟩, steps13_sub20 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_824 : 824 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 824 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_42.getD 161 ⟨0, .loop 0, 0, []⟩, steps13_sub42 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_chunk32 : ∀ i ∈ List.range' 800 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 800 ∨ i = 801 ∨ i = 802 ∨ i = 803 ∨ i = 804 ∨ i = 805 ∨ i = 806 ∨ i = 807 ∨ i = 808 ∨ i = 809 ∨ i = 810 ∨ i = 811 ∨ i = 812 ∨ i = 813 ∨ i = 814 ∨ i = 815 ∨ i = 816 ∨ i = 817 ∨ i = 818 ∨ i = 819 ∨ i = 820 ∨ i = 821 ∨ i = 822 ∨ i = 823 ∨ i = 824 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_800, cov13_801, cov13_802, cov13_803, cov13_804, cov13_805, cov13_806, cov13_807, cov13_808, cov13_809, cov13_810, cov13_811, cov13_812, cov13_813, cov13_814, cov13_815, cov13_816, cov13_817, cov13_818, cov13_819, cov13_820, cov13_821, cov13_822, cov13_823, cov13_824]

end SymPlGH.Paper.Census
