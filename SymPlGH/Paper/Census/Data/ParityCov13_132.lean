module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_3300 : 3300 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3300 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3301 : 3301 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3301 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_31.getD 239 ⟨0, .loop 0, 0, []⟩, steps13_sub31 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3302 : 3302 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3302 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3303 : 3303 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3303 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3304 : 3304 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3304 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_26.getD 66 ⟨0, .loop 0, 0, []⟩, steps13_sub26 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3305 : 3305 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3305 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3306 : 3306 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3306 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_0.getD 4 ⟨0, .loop 0, 0, []⟩, steps13_sub0 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3307 : 3307 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3307 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_31.getD 208 ⟨0, .loop 0, 0, []⟩, steps13_sub31 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3308 : 3308 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3308 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3309 : 3309 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3309 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_53.getD 41 ⟨0, .loop 0, 0, []⟩, steps13_sub53 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3310 : 3310 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3310 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_7.getD 11 ⟨0, .loop 0, 0, []⟩, steps13_sub7 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3311 : 3311 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3311 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_20.getD 5 ⟨0, .loop 0, 0, []⟩, steps13_sub20 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3312 : 3312 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3312 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_50.getD 113 ⟨0, .loop 0, 0, []⟩, steps13_sub50 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3313 : 3313 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3313 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3314 : 3314 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3314 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3315 : 3315 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3315 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3316 : 3316 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3316 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3317 : 3317 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3317 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_66.getD 135 ⟨0, .loop 0, 0, []⟩, steps13_sub66 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3318 : 3318 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3318 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3319 : 3319 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3319 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3320 : 3320 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3320 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_59.getD 50 ⟨0, .loop 0, 0, []⟩, steps13_sub59 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3321 : 3321 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3321 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_12.getD 34 ⟨0, .loop 0, 0, []⟩, steps13_sub12 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3322 : 3322 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3322 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_64.getD 73 ⟨0, .loop 0, 0, []⟩, steps13_sub64 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3323 : 3323 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3323 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_19.getD 186 ⟨0, .loop 0, 0, []⟩, steps13_sub19 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3324 : 3324 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3324 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_12.getD 154 ⟨0, .loop 0, 0, []⟩, steps13_sub12 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_chunk132 : ∀ i ∈ List.range' 3300 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 3300 ∨ i = 3301 ∨ i = 3302 ∨ i = 3303 ∨ i = 3304 ∨ i = 3305 ∨ i = 3306 ∨ i = 3307 ∨ i = 3308 ∨ i = 3309 ∨ i = 3310 ∨ i = 3311 ∨ i = 3312 ∨ i = 3313 ∨ i = 3314 ∨ i = 3315 ∨ i = 3316 ∨ i = 3317 ∨ i = 3318 ∨ i = 3319 ∨ i = 3320 ∨ i = 3321 ∨ i = 3322 ∨ i = 3323 ∨ i = 3324 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_3300, cov13_3301, cov13_3302, cov13_3303, cov13_3304, cov13_3305, cov13_3306, cov13_3307, cov13_3308, cov13_3309, cov13_3310, cov13_3311, cov13_3312, cov13_3313, cov13_3314, cov13_3315, cov13_3316, cov13_3317, cov13_3318, cov13_3319, cov13_3320, cov13_3321, cov13_3322, cov13_3323, cov13_3324]

end SymPlGH.Paper.Census
