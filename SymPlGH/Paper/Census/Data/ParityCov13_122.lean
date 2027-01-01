module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_3050 : 3050 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3050 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3051 : 3051 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3051 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_4.getD 229 ⟨0, .loop 0, 0, []⟩, steps13_sub4 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3052 : 3052 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3052 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_59.getD 245 ⟨0, .loop 0, 0, []⟩, steps13_sub59 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3053 : 3053 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3053 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_30.getD 219 ⟨0, .loop 0, 0, []⟩, steps13_sub30 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3054 : 3054 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3054 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3055 : 3055 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3055 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3056 : 3056 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3056 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_67.getD 229 ⟨0, .loop 0, 0, []⟩, steps13_sub67 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3057 : 3057 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3057 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_1.getD 154 ⟨0, .loop 0, 0, []⟩, steps13_sub1 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3058 : 3058 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3058 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_27.getD 199 ⟨0, .loop 0, 0, []⟩, steps13_sub27 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3059 : 3059 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3059 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_22.getD 2 ⟨0, .loop 0, 0, []⟩, steps13_sub22 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3060 : 3060 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3060 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3061 : 3061 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3061 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_39.getD 188 ⟨0, .loop 0, 0, []⟩, steps13_sub39 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3062 : 3062 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3062 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_68.getD 177 ⟨0, .loop 0, 0, []⟩, steps13_sub68 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3063 : 3063 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3063 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_30.getD 207 ⟨0, .loop 0, 0, []⟩, steps13_sub30 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3064 : 3064 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3064 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3065 : 3065 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3065 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_4.getD 145 ⟨0, .loop 0, 0, []⟩, steps13_sub4 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3066 : 3066 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3066 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_19.getD 151 ⟨0, .loop 0, 0, []⟩, steps13_sub19 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3067 : 3067 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3067 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_1.getD 234 ⟨0, .loop 0, 0, []⟩, steps13_sub1 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3068 : 3068 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3068 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3069 : 3069 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3069 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_26.getD 68 ⟨0, .loop 0, 0, []⟩, steps13_sub26 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3070 : 3070 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3070 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_29.getD 229 ⟨0, .loop 0, 0, []⟩, steps13_sub29 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3071 : 3071 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3071 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_28.getD 56 ⟨0, .loop 0, 0, []⟩, steps13_sub28 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3072 : 3072 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3072 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3073 : 3073 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3073 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_31.getD 116 ⟨0, .loop 0, 0, []⟩, steps13_sub31 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3074 : 3074 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3074 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_58.getD 24 ⟨0, .loop 0, 0, []⟩, steps13_sub58 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_chunk122 : ∀ i ∈ List.range' 3050 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 3050 ∨ i = 3051 ∨ i = 3052 ∨ i = 3053 ∨ i = 3054 ∨ i = 3055 ∨ i = 3056 ∨ i = 3057 ∨ i = 3058 ∨ i = 3059 ∨ i = 3060 ∨ i = 3061 ∨ i = 3062 ∨ i = 3063 ∨ i = 3064 ∨ i = 3065 ∨ i = 3066 ∨ i = 3067 ∨ i = 3068 ∨ i = 3069 ∨ i = 3070 ∨ i = 3071 ∨ i = 3072 ∨ i = 3073 ∨ i = 3074 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_3050, cov13_3051, cov13_3052, cov13_3053, cov13_3054, cov13_3055, cov13_3056, cov13_3057, cov13_3058, cov13_3059, cov13_3060, cov13_3061, cov13_3062, cov13_3063, cov13_3064, cov13_3065, cov13_3066, cov13_3067, cov13_3068, cov13_3069, cov13_3070, cov13_3071, cov13_3072, cov13_3073, cov13_3074]

end SymPlGH.Paper.Census
