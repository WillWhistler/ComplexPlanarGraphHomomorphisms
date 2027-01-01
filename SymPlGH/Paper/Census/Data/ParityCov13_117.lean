module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_2925 : 2925 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2925 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_16.getD 237 ⟨0, .loop 0, 0, []⟩, steps13_sub16 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2926 : 2926 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2926 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_6.getD 43 ⟨0, .loop 0, 0, []⟩, steps13_sub6 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2927 : 2927 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2927 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2928 : 2928 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2928 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_0.getD 92 ⟨0, .loop 0, 0, []⟩, steps13_sub0 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2929 : 2929 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2929 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2930 : 2930 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2930 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_65.getD 14 ⟨0, .loop 0, 0, []⟩, steps13_sub65 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2931 : 2931 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2931 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_37.getD 29 ⟨0, .loop 0, 0, []⟩, steps13_sub37 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2932 : 2932 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2932 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_12.getD 192 ⟨0, .loop 0, 0, []⟩, steps13_sub12 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2933 : 2933 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2933 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_10.getD 190 ⟨0, .loop 0, 0, []⟩, steps13_sub10 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2934 : 2934 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2934 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_35.getD 246 ⟨0, .loop 0, 0, []⟩, steps13_sub35 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2935 : 2935 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2935 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_8.getD 236 ⟨0, .loop 0, 0, []⟩, steps13_sub8 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2936 : 2936 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2936 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_2.getD 245 ⟨0, .loop 0, 0, []⟩, steps13_sub2 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2937 : 2937 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2937 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_33.getD 202 ⟨0, .loop 0, 0, []⟩, steps13_sub33 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2938 : 2938 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2938 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_28.getD 65 ⟨0, .loop 0, 0, []⟩, steps13_sub28 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2939 : 2939 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2939 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_64.getD 154 ⟨0, .loop 0, 0, []⟩, steps13_sub64 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2940 : 2940 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2940 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2941 : 2941 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2941 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2942 : 2942 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2942 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2943 : 2943 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2943 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_12.getD 234 ⟨0, .loop 0, 0, []⟩, steps13_sub12 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2944 : 2944 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2944 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2945 : 2945 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2945 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_11.getD 129 ⟨0, .loop 0, 0, []⟩, steps13_sub11 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2946 : 2946 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2946 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_18.getD 99 ⟨0, .loop 0, 0, []⟩, steps13_sub18 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2947 : 2947 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2947 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2948 : 2948 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2948 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_30.getD 166 ⟨0, .loop 0, 0, []⟩, steps13_sub30 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2949 : 2949 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2949 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_3.getD 80 ⟨0, .loop 0, 0, []⟩, steps13_sub3 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_chunk117 : ∀ i ∈ List.range' 2925 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 2925 ∨ i = 2926 ∨ i = 2927 ∨ i = 2928 ∨ i = 2929 ∨ i = 2930 ∨ i = 2931 ∨ i = 2932 ∨ i = 2933 ∨ i = 2934 ∨ i = 2935 ∨ i = 2936 ∨ i = 2937 ∨ i = 2938 ∨ i = 2939 ∨ i = 2940 ∨ i = 2941 ∨ i = 2942 ∨ i = 2943 ∨ i = 2944 ∨ i = 2945 ∨ i = 2946 ∨ i = 2947 ∨ i = 2948 ∨ i = 2949 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_2925, cov13_2926, cov13_2927, cov13_2928, cov13_2929, cov13_2930, cov13_2931, cov13_2932, cov13_2933, cov13_2934, cov13_2935, cov13_2936, cov13_2937, cov13_2938, cov13_2939, cov13_2940, cov13_2941, cov13_2942, cov13_2943, cov13_2944, cov13_2945, cov13_2946, cov13_2947, cov13_2948, cov13_2949]

end SymPlGH.Paper.Census
