module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_2900 : 2900 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2900 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_27.getD 234 ⟨0, .loop 0, 0, []⟩, steps13_sub27 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2901 : 2901 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2901 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_32.getD 191 ⟨0, .loop 0, 0, []⟩, steps13_sub32 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2902 : 2902 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2902 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_8.getD 119 ⟨0, .loop 0, 0, []⟩, steps13_sub8 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2903 : 2903 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2903 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_51.getD 100 ⟨0, .loop 0, 0, []⟩, steps13_sub51 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2904 : 2904 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2904 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_38.getD 87 ⟨0, .loop 0, 0, []⟩, steps13_sub38 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2905 : 2905 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2905 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_53.getD 123 ⟨0, .loop 0, 0, []⟩, steps13_sub53 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2906 : 2906 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2906 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_18.getD 161 ⟨0, .loop 0, 0, []⟩, steps13_sub18 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2907 : 2907 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2907 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_0.getD 13 ⟨0, .loop 0, 0, []⟩, steps13_sub0 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2908 : 2908 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2908 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2909 : 2909 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2909 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_18.getD 212 ⟨0, .loop 0, 0, []⟩, steps13_sub18 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2910 : 2910 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2910 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_20.getD 19 ⟨0, .loop 0, 0, []⟩, steps13_sub20 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2911 : 2911 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2911 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_27.getD 163 ⟨0, .loop 0, 0, []⟩, steps13_sub27 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2912 : 2912 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2912 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_11.getD 202 ⟨0, .loop 0, 0, []⟩, steps13_sub11 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2913 : 2913 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2913 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_9.getD 138 ⟨0, .loop 0, 0, []⟩, steps13_sub9 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2914 : 2914 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2914 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_37.getD 28 ⟨0, .loop 0, 0, []⟩, steps13_sub37 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2915 : 2915 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2915 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_23.getD 249 ⟨0, .loop 0, 0, []⟩, steps13_sub23 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2916 : 2916 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2916 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_68.getD 172 ⟨0, .loop 0, 0, []⟩, steps13_sub68 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2917 : 2917 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2917 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_12.getD 152 ⟨0, .loop 0, 0, []⟩, steps13_sub12 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2918 : 2918 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2918 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_13.getD 137 ⟨0, .loop 0, 0, []⟩, steps13_sub13 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2919 : 2919 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2919 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_10.getD 224 ⟨0, .loop 0, 0, []⟩, steps13_sub10 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2920 : 2920 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2920 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_43.getD 161 ⟨0, .loop 0, 0, []⟩, steps13_sub43 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2921 : 2921 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2921 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2922 : 2922 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2922 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_3.getD 113 ⟨0, .loop 0, 0, []⟩, steps13_sub3 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2923 : 2923 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2923 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_29.getD 42 ⟨0, .loop 0, 0, []⟩, steps13_sub29 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2924 : 2924 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2924 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_20.getD 55 ⟨0, .loop 0, 0, []⟩, steps13_sub20 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_chunk116 : ∀ i ∈ List.range' 2900 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 2900 ∨ i = 2901 ∨ i = 2902 ∨ i = 2903 ∨ i = 2904 ∨ i = 2905 ∨ i = 2906 ∨ i = 2907 ∨ i = 2908 ∨ i = 2909 ∨ i = 2910 ∨ i = 2911 ∨ i = 2912 ∨ i = 2913 ∨ i = 2914 ∨ i = 2915 ∨ i = 2916 ∨ i = 2917 ∨ i = 2918 ∨ i = 2919 ∨ i = 2920 ∨ i = 2921 ∨ i = 2922 ∨ i = 2923 ∨ i = 2924 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_2900, cov13_2901, cov13_2902, cov13_2903, cov13_2904, cov13_2905, cov13_2906, cov13_2907, cov13_2908, cov13_2909, cov13_2910, cov13_2911, cov13_2912, cov13_2913, cov13_2914, cov13_2915, cov13_2916, cov13_2917, cov13_2918, cov13_2919, cov13_2920, cov13_2921, cov13_2922, cov13_2923, cov13_2924]

end SymPlGH.Paper.Census
