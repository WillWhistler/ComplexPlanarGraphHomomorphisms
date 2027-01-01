module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_3350 : 3350 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3350 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_9.getD 18 ⟨0, .loop 0, 0, []⟩, steps13_sub9 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3351 : 3351 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3351 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_68.getD 176 ⟨0, .loop 0, 0, []⟩, steps13_sub68 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3352 : 3352 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3352 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_34.getD 220 ⟨0, .loop 0, 0, []⟩, steps13_sub34 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3353 : 3353 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3353 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_42.getD 62 ⟨0, .loop 0, 0, []⟩, steps13_sub42 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3354 : 3354 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3354 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_53.getD 37 ⟨0, .loop 0, 0, []⟩, steps13_sub53 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3355 : 3355 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3355 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_13.getD 105 ⟨0, .loop 0, 0, []⟩, steps13_sub13 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3356 : 3356 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3356 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_45.getD 185 ⟨0, .loop 0, 0, []⟩, steps13_sub45 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3357 : 3357 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3357 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_45.getD 223 ⟨0, .loop 0, 0, []⟩, steps13_sub45 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3358 : 3358 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3358 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_31.getD 34 ⟨0, .loop 0, 0, []⟩, steps13_sub31 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3359 : 3359 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3359 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_0.getD 240 ⟨0, .loop 0, 0, []⟩, steps13_sub0 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3360 : 3360 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3360 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_34.getD 56 ⟨0, .loop 0, 0, []⟩, steps13_sub34 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3361 : 3361 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3361 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_3.getD 39 ⟨0, .loop 0, 0, []⟩, steps13_sub3 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3362 : 3362 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3362 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_14.getD 86 ⟨0, .loop 0, 0, []⟩, steps13_sub14 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3363 : 3363 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3363 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3364 : 3364 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3364 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3365 : 3365 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3365 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_66.getD 146 ⟨0, .loop 0, 0, []⟩, steps13_sub66 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3366 : 3366 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3366 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_45.getD 146 ⟨0, .loop 0, 0, []⟩, steps13_sub45 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3367 : 3367 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3367 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_39.getD 62 ⟨0, .loop 0, 0, []⟩, steps13_sub39 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3368 : 3368 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3368 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_20.getD 16 ⟨0, .loop 0, 0, []⟩, steps13_sub20 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3369 : 3369 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3369 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3370 : 3370 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3370 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_27.getD 8 ⟨0, .loop 0, 0, []⟩, steps13_sub27 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3371 : 3371 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3371 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_31.getD 123 ⟨0, .loop 0, 0, []⟩, steps13_sub31 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3372 : 3372 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3372 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_4.getD 61 ⟨0, .loop 0, 0, []⟩, steps13_sub4 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3373 : 3373 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3373 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_55.getD 232 ⟨0, .loop 0, 0, []⟩, steps13_sub55 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3374 : 3374 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3374 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_chunk134 : ∀ i ∈ List.range' 3350 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 3350 ∨ i = 3351 ∨ i = 3352 ∨ i = 3353 ∨ i = 3354 ∨ i = 3355 ∨ i = 3356 ∨ i = 3357 ∨ i = 3358 ∨ i = 3359 ∨ i = 3360 ∨ i = 3361 ∨ i = 3362 ∨ i = 3363 ∨ i = 3364 ∨ i = 3365 ∨ i = 3366 ∨ i = 3367 ∨ i = 3368 ∨ i = 3369 ∨ i = 3370 ∨ i = 3371 ∨ i = 3372 ∨ i = 3373 ∨ i = 3374 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_3350, cov13_3351, cov13_3352, cov13_3353, cov13_3354, cov13_3355, cov13_3356, cov13_3357, cov13_3358, cov13_3359, cov13_3360, cov13_3361, cov13_3362, cov13_3363, cov13_3364, cov13_3365, cov13_3366, cov13_3367, cov13_3368, cov13_3369, cov13_3370, cov13_3371, cov13_3372, cov13_3373, cov13_3374]

end SymPlGH.Paper.Census
