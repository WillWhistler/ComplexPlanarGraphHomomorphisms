module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_2950 : 2950 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2950 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2951 : 2951 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2951 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_4.getD 109 ⟨0, .loop 0, 0, []⟩, steps13_sub4 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2952 : 2952 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2952 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_41.getD 183 ⟨0, .loop 0, 0, []⟩, steps13_sub41 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2953 : 2953 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2953 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_15.getD 24 ⟨0, .loop 0, 0, []⟩, steps13_sub15 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2954 : 2954 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2954 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_43.getD 159 ⟨0, .loop 0, 0, []⟩, steps13_sub43 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2955 : 2955 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2955 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_15.getD 174 ⟨0, .loop 0, 0, []⟩, steps13_sub15 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2956 : 2956 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2956 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2957 : 2957 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2957 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_43.getD 38 ⟨0, .loop 0, 0, []⟩, steps13_sub43 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2958 : 2958 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2958 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2959 : 2959 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2959 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2960 : 2960 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2960 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_29.getD 146 ⟨0, .loop 0, 0, []⟩, steps13_sub29 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2961 : 2961 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2961 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2962 : 2962 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2962 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_41.getD 106 ⟨0, .loop 0, 0, []⟩, steps13_sub41 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2963 : 2963 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2963 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2964 : 2964 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2964 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_57.getD 238 ⟨0, .loop 0, 0, []⟩, steps13_sub57 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2965 : 2965 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2965 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_38.getD 126 ⟨0, .loop 0, 0, []⟩, steps13_sub38 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2966 : 2966 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2966 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2967 : 2967 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2967 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_7.getD 128 ⟨0, .loop 0, 0, []⟩, steps13_sub7 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2968 : 2968 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2968 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2969 : 2969 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2969 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_13.getD 138 ⟨0, .loop 0, 0, []⟩, steps13_sub13 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2970 : 2970 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2970 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_38.getD 204 ⟨0, .loop 0, 0, []⟩, steps13_sub38 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2971 : 2971 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2971 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_19.getD 64 ⟨0, .loop 0, 0, []⟩, steps13_sub19 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2972 : 2972 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2972 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2973 : 2973 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2973 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2974 : 2974 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2974 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_43.getD 188 ⟨0, .loop 0, 0, []⟩, steps13_sub43 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_chunk118 : ∀ i ∈ List.range' 2950 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 2950 ∨ i = 2951 ∨ i = 2952 ∨ i = 2953 ∨ i = 2954 ∨ i = 2955 ∨ i = 2956 ∨ i = 2957 ∨ i = 2958 ∨ i = 2959 ∨ i = 2960 ∨ i = 2961 ∨ i = 2962 ∨ i = 2963 ∨ i = 2964 ∨ i = 2965 ∨ i = 2966 ∨ i = 2967 ∨ i = 2968 ∨ i = 2969 ∨ i = 2970 ∨ i = 2971 ∨ i = 2972 ∨ i = 2973 ∨ i = 2974 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_2950, cov13_2951, cov13_2952, cov13_2953, cov13_2954, cov13_2955, cov13_2956, cov13_2957, cov13_2958, cov13_2959, cov13_2960, cov13_2961, cov13_2962, cov13_2963, cov13_2964, cov13_2965, cov13_2966, cov13_2967, cov13_2968, cov13_2969, cov13_2970, cov13_2971, cov13_2972, cov13_2973, cov13_2974]

end SymPlGH.Paper.Census
