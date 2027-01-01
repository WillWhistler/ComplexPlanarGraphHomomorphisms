module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_900 : 900 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 900 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_25.getD 43 ⟨0, .loop 0, 0, []⟩, steps13_sub25 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_901 : 901 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 901 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_54.getD 139 ⟨0, .loop 0, 0, []⟩, steps13_sub54 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_902 : 902 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 902 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_14.getD 4 ⟨0, .loop 0, 0, []⟩, steps13_sub14 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_903 : 903 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 903 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_67.getD 36 ⟨0, .loop 0, 0, []⟩, steps13_sub67 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_904 : 904 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 904 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_65.getD 133 ⟨0, .loop 0, 0, []⟩, steps13_sub65 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_905 : 905 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 905 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_8.getD 7 ⟨0, .loop 0, 0, []⟩, steps13_sub8 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_906 : 906 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 906 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_1.getD 147 ⟨0, .loop 0, 0, []⟩, steps13_sub1 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_907 : 907 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 907 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_41.getD 144 ⟨0, .loop 0, 0, []⟩, steps13_sub41 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_908 : 908 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 908 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_41.getD 188 ⟨0, .loop 0, 0, []⟩, steps13_sub41 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_909 : 909 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 909 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_58.getD 228 ⟨0, .loop 0, 0, []⟩, steps13_sub58 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_910 : 910 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 910 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_17.getD 106 ⟨0, .loop 0, 0, []⟩, steps13_sub17 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_911 : 911 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 911 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_9.getD 177 ⟨0, .loop 0, 0, []⟩, steps13_sub9 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_912 : 912 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 912 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_23.getD 199 ⟨0, .loop 0, 0, []⟩, steps13_sub23 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_913 : 913 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 913 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_10.getD 38 ⟨0, .loop 0, 0, []⟩, steps13_sub10 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_914 : 914 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 914 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_10.getD 2 ⟨0, .loop 0, 0, []⟩, steps13_sub10 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_915 : 915 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 915 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_65.getD 244 ⟨0, .loop 0, 0, []⟩, steps13_sub65 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_916 : 916 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 916 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_917 : 917 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 917 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_28.getD 99 ⟨0, .loop 0, 0, []⟩, steps13_sub28 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_918 : 918 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 918 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_45.getD 187 ⟨0, .loop 0, 0, []⟩, steps13_sub45 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_919 : 919 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 919 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_38.getD 9 ⟨0, .loop 0, 0, []⟩, steps13_sub38 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_920 : 920 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 920 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_921 : 921 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 921 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_18.getD 213 ⟨0, .loop 0, 0, []⟩, steps13_sub18 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_922 : 922 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 922 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_923 : 923 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 923 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_30.getD 49 ⟨0, .loop 0, 0, []⟩, steps13_sub30 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_924 : 924 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 924 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_59.getD 173 ⟨0, .loop 0, 0, []⟩, steps13_sub59 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_chunk36 : ∀ i ∈ List.range' 900 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 900 ∨ i = 901 ∨ i = 902 ∨ i = 903 ∨ i = 904 ∨ i = 905 ∨ i = 906 ∨ i = 907 ∨ i = 908 ∨ i = 909 ∨ i = 910 ∨ i = 911 ∨ i = 912 ∨ i = 913 ∨ i = 914 ∨ i = 915 ∨ i = 916 ∨ i = 917 ∨ i = 918 ∨ i = 919 ∨ i = 920 ∨ i = 921 ∨ i = 922 ∨ i = 923 ∨ i = 924 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_900, cov13_901, cov13_902, cov13_903, cov13_904, cov13_905, cov13_906, cov13_907, cov13_908, cov13_909, cov13_910, cov13_911, cov13_912, cov13_913, cov13_914, cov13_915, cov13_916, cov13_917, cov13_918, cov13_919, cov13_920, cov13_921, cov13_922, cov13_923, cov13_924]

end SymPlGH.Paper.Census
