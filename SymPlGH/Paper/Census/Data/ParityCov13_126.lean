module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_3150 : 3150 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3150 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_24.getD 146 ⟨0, .loop 0, 0, []⟩, steps13_sub24 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3151 : 3151 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3151 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_2.getD 240 ⟨0, .loop 0, 0, []⟩, steps13_sub2 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3152 : 3152 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3152 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3153 : 3153 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3153 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_5.getD 134 ⟨0, .loop 0, 0, []⟩, steps13_sub5 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3154 : 3154 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3154 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_3.getD 239 ⟨0, .loop 0, 0, []⟩, steps13_sub3 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3155 : 3155 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3155 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_38.getD 234 ⟨0, .loop 0, 0, []⟩, steps13_sub38 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3156 : 3156 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3156 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_67.getD 121 ⟨0, .loop 0, 0, []⟩, steps13_sub67 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3157 : 3157 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3157 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_8.getD 39 ⟨0, .loop 0, 0, []⟩, steps13_sub8 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3158 : 3158 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3158 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_36.getD 153 ⟨0, .loop 0, 0, []⟩, steps13_sub36 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3159 : 3159 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3159 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_20.getD 195 ⟨0, .loop 0, 0, []⟩, steps13_sub20 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3160 : 3160 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3160 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_12.getD 157 ⟨0, .loop 0, 0, []⟩, steps13_sub12 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3161 : 3161 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3161 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_24.getD 65 ⟨0, .loop 0, 0, []⟩, steps13_sub24 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3162 : 3162 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3162 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_24.getD 220 ⟨0, .loop 0, 0, []⟩, steps13_sub24 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3163 : 3163 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3163 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_29.getD 149 ⟨0, .loop 0, 0, []⟩, steps13_sub29 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3164 : 3164 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3164 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_48.getD 222 ⟨0, .loop 0, 0, []⟩, steps13_sub48 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3165 : 3165 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3165 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_15.getD 61 ⟨0, .loop 0, 0, []⟩, steps13_sub15 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3166 : 3166 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3166 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_52.getD 110 ⟨0, .loop 0, 0, []⟩, steps13_sub52 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3167 : 3167 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3167 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3168 : 3168 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3168 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_20.getD 166 ⟨0, .loop 0, 0, []⟩, steps13_sub20 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3169 : 3169 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3169 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_47.getD 194 ⟨0, .loop 0, 0, []⟩, steps13_sub47 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3170 : 3170 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3170 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_28.getD 22 ⟨0, .loop 0, 0, []⟩, steps13_sub28 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3171 : 3171 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3171 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3172 : 3172 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3172 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3173 : 3173 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3173 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3174 : 3174 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3174 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_chunk126 : ∀ i ∈ List.range' 3150 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 3150 ∨ i = 3151 ∨ i = 3152 ∨ i = 3153 ∨ i = 3154 ∨ i = 3155 ∨ i = 3156 ∨ i = 3157 ∨ i = 3158 ∨ i = 3159 ∨ i = 3160 ∨ i = 3161 ∨ i = 3162 ∨ i = 3163 ∨ i = 3164 ∨ i = 3165 ∨ i = 3166 ∨ i = 3167 ∨ i = 3168 ∨ i = 3169 ∨ i = 3170 ∨ i = 3171 ∨ i = 3172 ∨ i = 3173 ∨ i = 3174 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_3150, cov13_3151, cov13_3152, cov13_3153, cov13_3154, cov13_3155, cov13_3156, cov13_3157, cov13_3158, cov13_3159, cov13_3160, cov13_3161, cov13_3162, cov13_3163, cov13_3164, cov13_3165, cov13_3166, cov13_3167, cov13_3168, cov13_3169, cov13_3170, cov13_3171, cov13_3172, cov13_3173, cov13_3174]

end SymPlGH.Paper.Census
