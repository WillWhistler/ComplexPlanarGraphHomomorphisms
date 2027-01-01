module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_3925 : 3925 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3925 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_39.getD 146 ⟨0, .loop 0, 0, []⟩, steps13_sub39 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3926 : 3926 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3926 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_52.getD 41 ⟨0, .loop 0, 0, []⟩, steps13_sub52 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3927 : 3927 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3927 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_53.getD 201 ⟨0, .loop 0, 0, []⟩, steps13_sub53 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3928 : 3928 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3928 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_63.getD 136 ⟨0, .loop 0, 0, []⟩, steps13_sub63 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3929 : 3929 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3929 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_51.getD 128 ⟨0, .loop 0, 0, []⟩, steps13_sub51 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3930 : 3930 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3930 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3931 : 3931 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3931 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_4.getD 58 ⟨0, .loop 0, 0, []⟩, steps13_sub4 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3932 : 3932 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3932 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_22.getD 146 ⟨0, .loop 0, 0, []⟩, steps13_sub22 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3933 : 3933 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3933 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_23.getD 242 ⟨0, .loop 0, 0, []⟩, steps13_sub23 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3934 : 3934 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3934 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_69.getD 182 ⟨0, .loop 0, 0, []⟩, steps13_sub69 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3935 : 3935 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3935 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_40.getD 49 ⟨0, .loop 0, 0, []⟩, steps13_sub40 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3936 : 3936 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3936 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_40.getD 11 ⟨0, .loop 0, 0, []⟩, steps13_sub40 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3937 : 3937 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3937 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_30.getD 175 ⟨0, .loop 0, 0, []⟩, steps13_sub30 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3938 : 3938 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3938 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_4.getD 66 ⟨0, .loop 0, 0, []⟩, steps13_sub4 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3939 : 3939 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3939 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3940 : 3940 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3940 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_19.getD 221 ⟨0, .loop 0, 0, []⟩, steps13_sub19 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3941 : 3941 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3941 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3942 : 3942 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3942 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3943 : 3943 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3943 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3944 : 3944 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3944 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3945 : 3945 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3945 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_13.getD 135 ⟨0, .loop 0, 0, []⟩, steps13_sub13 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3946 : 3946 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3946 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_65.getD 204 ⟨0, .loop 0, 0, []⟩, steps13_sub65 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3947 : 3947 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3947 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_60.getD 153 ⟨0, .loop 0, 0, []⟩, steps13_sub60 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3948 : 3948 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3948 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_24.getD 104 ⟨0, .loop 0, 0, []⟩, steps13_sub24 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3949 : 3949 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3949 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_30.getD 172 ⟨0, .loop 0, 0, []⟩, steps13_sub30 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_chunk157 : ∀ i ∈ List.range' 3925 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 3925 ∨ i = 3926 ∨ i = 3927 ∨ i = 3928 ∨ i = 3929 ∨ i = 3930 ∨ i = 3931 ∨ i = 3932 ∨ i = 3933 ∨ i = 3934 ∨ i = 3935 ∨ i = 3936 ∨ i = 3937 ∨ i = 3938 ∨ i = 3939 ∨ i = 3940 ∨ i = 3941 ∨ i = 3942 ∨ i = 3943 ∨ i = 3944 ∨ i = 3945 ∨ i = 3946 ∨ i = 3947 ∨ i = 3948 ∨ i = 3949 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_3925, cov13_3926, cov13_3927, cov13_3928, cov13_3929, cov13_3930, cov13_3931, cov13_3932, cov13_3933, cov13_3934, cov13_3935, cov13_3936, cov13_3937, cov13_3938, cov13_3939, cov13_3940, cov13_3941, cov13_3942, cov13_3943, cov13_3944, cov13_3945, cov13_3946, cov13_3947, cov13_3948, cov13_3949]

end SymPlGH.Paper.Census
