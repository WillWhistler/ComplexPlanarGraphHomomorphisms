module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_3275 : 3275 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3275 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3276 : 3276 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3276 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_1.getD 78 ⟨0, .loop 0, 0, []⟩, steps13_sub1 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3277 : 3277 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3277 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_60.getD 192 ⟨0, .loop 0, 0, []⟩, steps13_sub60 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3278 : 3278 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3278 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_8.getD 193 ⟨0, .loop 0, 0, []⟩, steps13_sub8 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3279 : 3279 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3279 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_3.getD 157 ⟨0, .loop 0, 0, []⟩, steps13_sub3 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3280 : 3280 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3280 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_5.getD 177 ⟨0, .loop 0, 0, []⟩, steps13_sub5 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3281 : 3281 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3281 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_3.getD 159 ⟨0, .loop 0, 0, []⟩, steps13_sub3 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3282 : 3282 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3282 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_36.getD 39 ⟨0, .loop 0, 0, []⟩, steps13_sub36 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3283 : 3283 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3283 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_27.getD 3 ⟨0, .loop 0, 0, []⟩, steps13_sub27 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3284 : 3284 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3284 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_46.getD 91 ⟨0, .loop 0, 0, []⟩, steps13_sub46 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3285 : 3285 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3285 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_16.getD 37 ⟨0, .loop 0, 0, []⟩, steps13_sub16 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3286 : 3286 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3286 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_27.getD 118 ⟨0, .loop 0, 0, []⟩, steps13_sub27 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3287 : 3287 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3287 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_4.getD 146 ⟨0, .loop 0, 0, []⟩, steps13_sub4 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3288 : 3288 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3288 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_8.getD 158 ⟨0, .loop 0, 0, []⟩, steps13_sub8 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3289 : 3289 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3289 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_3.getD 155 ⟨0, .loop 0, 0, []⟩, steps13_sub3 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3290 : 3290 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3290 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3291 : 3291 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3291 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3292 : 3292 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3292 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_15.getD 182 ⟨0, .loop 0, 0, []⟩, steps13_sub15 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3293 : 3293 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3293 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_31.getD 38 ⟨0, .loop 0, 0, []⟩, steps13_sub31 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3294 : 3294 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3294 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3295 : 3295 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3295 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3296 : 3296 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3296 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_19.getD 218 ⟨0, .loop 0, 0, []⟩, steps13_sub19 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3297 : 3297 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3297 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_49.getD 237 ⟨0, .loop 0, 0, []⟩, steps13_sub49 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3298 : 3298 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3298 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_5.getD 92 ⟨0, .loop 0, 0, []⟩, steps13_sub5 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3299 : 3299 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3299 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_chunk131 : ∀ i ∈ List.range' 3275 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 3275 ∨ i = 3276 ∨ i = 3277 ∨ i = 3278 ∨ i = 3279 ∨ i = 3280 ∨ i = 3281 ∨ i = 3282 ∨ i = 3283 ∨ i = 3284 ∨ i = 3285 ∨ i = 3286 ∨ i = 3287 ∨ i = 3288 ∨ i = 3289 ∨ i = 3290 ∨ i = 3291 ∨ i = 3292 ∨ i = 3293 ∨ i = 3294 ∨ i = 3295 ∨ i = 3296 ∨ i = 3297 ∨ i = 3298 ∨ i = 3299 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_3275, cov13_3276, cov13_3277, cov13_3278, cov13_3279, cov13_3280, cov13_3281, cov13_3282, cov13_3283, cov13_3284, cov13_3285, cov13_3286, cov13_3287, cov13_3288, cov13_3289, cov13_3290, cov13_3291, cov13_3292, cov13_3293, cov13_3294, cov13_3295, cov13_3296, cov13_3297, cov13_3298, cov13_3299]

end SymPlGH.Paper.Census
