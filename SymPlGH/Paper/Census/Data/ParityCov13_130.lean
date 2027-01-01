module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_3250 : 3250 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3250 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_32.getD 80 ⟨0, .loop 0, 0, []⟩, steps13_sub32 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3251 : 3251 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3251 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_59.getD 247 ⟨0, .loop 0, 0, []⟩, steps13_sub59 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3252 : 3252 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3252 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_6.getD 110 ⟨0, .loop 0, 0, []⟩, steps13_sub6 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3253 : 3253 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3253 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3254 : 3254 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3254 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3255 : 3255 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3255 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_22.getD 194 ⟨0, .loop 0, 0, []⟩, steps13_sub22 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3256 : 3256 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3256 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_37.getD 223 ⟨0, .loop 0, 0, []⟩, steps13_sub37 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3257 : 3257 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3257 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_11.getD 11 ⟨0, .loop 0, 0, []⟩, steps13_sub11 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3258 : 3258 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3258 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_36.getD 123 ⟨0, .loop 0, 0, []⟩, steps13_sub36 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3259 : 3259 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3259 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_15.getD 58 ⟨0, .loop 0, 0, []⟩, steps13_sub15 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3260 : 3260 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3260 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_43.getD 200 ⟨0, .loop 0, 0, []⟩, steps13_sub43 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3261 : 3261 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3261 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_68.getD 52 ⟨0, .loop 0, 0, []⟩, steps13_sub68 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3262 : 3262 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3262 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3263 : 3263 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3263 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3264 : 3264 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3264 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_56.getD 215 ⟨0, .loop 0, 0, []⟩, steps13_sub56 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3265 : 3265 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3265 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_31.getD 155 ⟨0, .loop 0, 0, []⟩, steps13_sub31 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3266 : 3266 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3266 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3267 : 3267 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3267 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_7.getD 10 ⟨0, .loop 0, 0, []⟩, steps13_sub7 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3268 : 3268 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3268 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_48.getD 23 ⟨0, .loop 0, 0, []⟩, steps13_sub48 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3269 : 3269 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3269 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_29.getD 117 ⟨0, .loop 0, 0, []⟩, steps13_sub29 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3270 : 3270 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3270 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_16.getD 49 ⟨0, .loop 0, 0, []⟩, steps13_sub16 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3271 : 3271 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3271 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_40.getD 199 ⟨0, .loop 0, 0, []⟩, steps13_sub40 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3272 : 3272 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3272 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_45.getD 31 ⟨0, .loop 0, 0, []⟩, steps13_sub45 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3273 : 3273 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3273 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_21.getD 22 ⟨0, .loop 0, 0, []⟩, steps13_sub21 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3274 : 3274 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3274 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_12.getD 228 ⟨0, .loop 0, 0, []⟩, steps13_sub12 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_chunk130 : ∀ i ∈ List.range' 3250 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 3250 ∨ i = 3251 ∨ i = 3252 ∨ i = 3253 ∨ i = 3254 ∨ i = 3255 ∨ i = 3256 ∨ i = 3257 ∨ i = 3258 ∨ i = 3259 ∨ i = 3260 ∨ i = 3261 ∨ i = 3262 ∨ i = 3263 ∨ i = 3264 ∨ i = 3265 ∨ i = 3266 ∨ i = 3267 ∨ i = 3268 ∨ i = 3269 ∨ i = 3270 ∨ i = 3271 ∨ i = 3272 ∨ i = 3273 ∨ i = 3274 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_3250, cov13_3251, cov13_3252, cov13_3253, cov13_3254, cov13_3255, cov13_3256, cov13_3257, cov13_3258, cov13_3259, cov13_3260, cov13_3261, cov13_3262, cov13_3263, cov13_3264, cov13_3265, cov13_3266, cov13_3267, cov13_3268, cov13_3269, cov13_3270, cov13_3271, cov13_3272, cov13_3273, cov13_3274]

end SymPlGH.Paper.Census
