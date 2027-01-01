module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_3075 : 3075 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3075 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3076 : 3076 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3076 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3077 : 3077 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3077 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_24.getD 71 ⟨0, .loop 0, 0, []⟩, steps13_sub24 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3078 : 3078 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3078 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3079 : 3079 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3079 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3080 : 3080 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3080 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3081 : 3081 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3081 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_2.getD 211 ⟨0, .loop 0, 0, []⟩, steps13_sub2 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3082 : 3082 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3082 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3083 : 3083 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3083 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_24.getD 186 ⟨0, .loop 0, 0, []⟩, steps13_sub24 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3084 : 3084 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3084 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_58.getD 233 ⟨0, .loop 0, 0, []⟩, steps13_sub58 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3085 : 3085 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3085 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_17.getD 224 ⟨0, .loop 0, 0, []⟩, steps13_sub17 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3086 : 3086 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3086 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_1.getD 186 ⟨0, .loop 0, 0, []⟩, steps13_sub1 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3087 : 3087 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3087 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_57.getD 89 ⟨0, .loop 0, 0, []⟩, steps13_sub57 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3088 : 3088 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3088 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_20.getD 7 ⟨0, .loop 0, 0, []⟩, steps13_sub20 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3089 : 3089 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3089 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_29.getD 1 ⟨0, .loop 0, 0, []⟩, steps13_sub29 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3090 : 3090 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3090 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3091 : 3091 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3091 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_25.getD 9 ⟨0, .loop 0, 0, []⟩, steps13_sub25 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3092 : 3092 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3092 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_26.getD 176 ⟨0, .loop 0, 0, []⟩, steps13_sub26 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3093 : 3093 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3093 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_13.getD 101 ⟨0, .loop 0, 0, []⟩, steps13_sub13 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3094 : 3094 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3094 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_10.getD 33 ⟨0, .loop 0, 0, []⟩, steps13_sub10 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3095 : 3095 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3095 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_9.getD 247 ⟨0, .loop 0, 0, []⟩, steps13_sub9 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3096 : 3096 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3096 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_9.getD 61 ⟨0, .loop 0, 0, []⟩, steps13_sub9 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3097 : 3097 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3097 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_50.getD 235 ⟨0, .loop 0, 0, []⟩, steps13_sub50 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3098 : 3098 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3098 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_42.getD 160 ⟨0, .loop 0, 0, []⟩, steps13_sub42 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3099 : 3099 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3099 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_31.getD 120 ⟨0, .loop 0, 0, []⟩, steps13_sub31 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_chunk123 : ∀ i ∈ List.range' 3075 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 3075 ∨ i = 3076 ∨ i = 3077 ∨ i = 3078 ∨ i = 3079 ∨ i = 3080 ∨ i = 3081 ∨ i = 3082 ∨ i = 3083 ∨ i = 3084 ∨ i = 3085 ∨ i = 3086 ∨ i = 3087 ∨ i = 3088 ∨ i = 3089 ∨ i = 3090 ∨ i = 3091 ∨ i = 3092 ∨ i = 3093 ∨ i = 3094 ∨ i = 3095 ∨ i = 3096 ∨ i = 3097 ∨ i = 3098 ∨ i = 3099 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_3075, cov13_3076, cov13_3077, cov13_3078, cov13_3079, cov13_3080, cov13_3081, cov13_3082, cov13_3083, cov13_3084, cov13_3085, cov13_3086, cov13_3087, cov13_3088, cov13_3089, cov13_3090, cov13_3091, cov13_3092, cov13_3093, cov13_3094, cov13_3095, cov13_3096, cov13_3097, cov13_3098, cov13_3099]

end SymPlGH.Paper.Census
