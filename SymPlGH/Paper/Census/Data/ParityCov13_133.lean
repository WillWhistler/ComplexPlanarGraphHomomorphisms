module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_3325 : 3325 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3325 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3326 : 3326 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3326 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_19.getD 223 ⟨0, .loop 0, 0, []⟩, steps13_sub19 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3327 : 3327 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3327 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_31.getD 115 ⟨0, .loop 0, 0, []⟩, steps13_sub31 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3328 : 3328 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3328 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3329 : 3329 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3329 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_64.getD 2 ⟨0, .loop 0, 0, []⟩, steps13_sub64 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3330 : 3330 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3330 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_3.getD 72 ⟨0, .loop 0, 0, []⟩, steps13_sub3 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3331 : 3331 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3331 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_69.getD 76 ⟨0, .loop 0, 0, []⟩, steps13_sub69 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3332 : 3332 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3332 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_18.getD 206 ⟨0, .loop 0, 0, []⟩, steps13_sub18 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3333 : 3333 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3333 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_27.getD 166 ⟨0, .loop 0, 0, []⟩, steps13_sub27 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3334 : 3334 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3334 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_45.getD 144 ⟨0, .loop 0, 0, []⟩, steps13_sub45 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3335 : 3335 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3335 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_5.getD 16 ⟨0, .loop 0, 0, []⟩, steps13_sub5 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3336 : 3336 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3336 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_69.getD 40 ⟨0, .loop 0, 0, []⟩, steps13_sub69 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3337 : 3337 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3337 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3338 : 3338 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3338 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_20.getD 6 ⟨0, .loop 0, 0, []⟩, steps13_sub20 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3339 : 3339 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3339 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_52.getD 103 ⟨0, .loop 0, 0, []⟩, steps13_sub52 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3340 : 3340 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3340 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_21.getD 70 ⟨0, .loop 0, 0, []⟩, steps13_sub21 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3341 : 3341 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3341 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_6.getD 159 ⟨0, .loop 0, 0, []⟩, steps13_sub6 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3342 : 3342 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3342 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_4.getD 111 ⟨0, .loop 0, 0, []⟩, steps13_sub4 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3343 : 3343 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3343 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_9.getD 107 ⟨0, .loop 0, 0, []⟩, steps13_sub9 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3344 : 3344 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3344 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_25.getD 247 ⟨0, .loop 0, 0, []⟩, steps13_sub25 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3345 : 3345 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3345 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_69.getD 144 ⟨0, .loop 0, 0, []⟩, steps13_sub69 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3346 : 3346 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3346 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3347 : 3347 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3347 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_20.getD 12 ⟨0, .loop 0, 0, []⟩, steps13_sub20 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3348 : 3348 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3348 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_11.getD 61 ⟨0, .loop 0, 0, []⟩, steps13_sub11 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3349 : 3349 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3349 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_2.getD 213 ⟨0, .loop 0, 0, []⟩, steps13_sub2 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_chunk133 : ∀ i ∈ List.range' 3325 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 3325 ∨ i = 3326 ∨ i = 3327 ∨ i = 3328 ∨ i = 3329 ∨ i = 3330 ∨ i = 3331 ∨ i = 3332 ∨ i = 3333 ∨ i = 3334 ∨ i = 3335 ∨ i = 3336 ∨ i = 3337 ∨ i = 3338 ∨ i = 3339 ∨ i = 3340 ∨ i = 3341 ∨ i = 3342 ∨ i = 3343 ∨ i = 3344 ∨ i = 3345 ∨ i = 3346 ∨ i = 3347 ∨ i = 3348 ∨ i = 3349 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_3325, cov13_3326, cov13_3327, cov13_3328, cov13_3329, cov13_3330, cov13_3331, cov13_3332, cov13_3333, cov13_3334, cov13_3335, cov13_3336, cov13_3337, cov13_3338, cov13_3339, cov13_3340, cov13_3341, cov13_3342, cov13_3343, cov13_3344, cov13_3345, cov13_3346, cov13_3347, cov13_3348, cov13_3349]

end SymPlGH.Paper.Census
