module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_3400 : 3400 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3400 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_27.getD 9 ⟨0, .loop 0, 0, []⟩, steps13_sub27 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3401 : 3401 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3401 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3402 : 3402 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3402 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_55.getD 119 ⟨0, .loop 0, 0, []⟩, steps13_sub55 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3403 : 3403 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3403 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_33.getD 9 ⟨0, .loop 0, 0, []⟩, steps13_sub33 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3404 : 3404 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3404 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_38.getD 203 ⟨0, .loop 0, 0, []⟩, steps13_sub38 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3405 : 3405 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3405 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_30.getD 84 ⟨0, .loop 0, 0, []⟩, steps13_sub30 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3406 : 3406 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3406 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_53.getD 35 ⟨0, .loop 0, 0, []⟩, steps13_sub53 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3407 : 3407 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3407 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_46.getD 15 ⟨0, .loop 0, 0, []⟩, steps13_sub46 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3408 : 3408 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3408 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_49.getD 10 ⟨0, .loop 0, 0, []⟩, steps13_sub49 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3409 : 3409 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3409 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_51.getD 169 ⟨0, .loop 0, 0, []⟩, steps13_sub51 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3410 : 3410 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3410 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_31.getD 124 ⟨0, .loop 0, 0, []⟩, steps13_sub31 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3411 : 3411 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3411 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3412 : 3412 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3412 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3413 : 3413 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3413 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3414 : 3414 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3414 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_5.getD 121 ⟨0, .loop 0, 0, []⟩, steps13_sub5 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3415 : 3415 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3415 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_12.getD 159 ⟨0, .loop 0, 0, []⟩, steps13_sub12 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3416 : 3416 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3416 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_30.getD 128 ⟨0, .loop 0, 0, []⟩, steps13_sub30 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3417 : 3417 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3417 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3418 : 3418 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3418 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_27.getD 1 ⟨0, .loop 0, 0, []⟩, steps13_sub27 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3419 : 3419 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3419 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3420 : 3420 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3420 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_15.getD 108 ⟨0, .loop 0, 0, []⟩, steps13_sub15 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3421 : 3421 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3421 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3422 : 3422 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3422 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_6.getD 188 ⟨0, .loop 0, 0, []⟩, steps13_sub6 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3423 : 3423 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3423 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_63.getD 211 ⟨0, .loop 0, 0, []⟩, steps13_sub63 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3424 : 3424 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3424 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_0.getD 246 ⟨0, .loop 0, 0, []⟩, steps13_sub0 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_chunk136 : ∀ i ∈ List.range' 3400 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 3400 ∨ i = 3401 ∨ i = 3402 ∨ i = 3403 ∨ i = 3404 ∨ i = 3405 ∨ i = 3406 ∨ i = 3407 ∨ i = 3408 ∨ i = 3409 ∨ i = 3410 ∨ i = 3411 ∨ i = 3412 ∨ i = 3413 ∨ i = 3414 ∨ i = 3415 ∨ i = 3416 ∨ i = 3417 ∨ i = 3418 ∨ i = 3419 ∨ i = 3420 ∨ i = 3421 ∨ i = 3422 ∨ i = 3423 ∨ i = 3424 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_3400, cov13_3401, cov13_3402, cov13_3403, cov13_3404, cov13_3405, cov13_3406, cov13_3407, cov13_3408, cov13_3409, cov13_3410, cov13_3411, cov13_3412, cov13_3413, cov13_3414, cov13_3415, cov13_3416, cov13_3417, cov13_3418, cov13_3419, cov13_3420, cov13_3421, cov13_3422, cov13_3423, cov13_3424]

end SymPlGH.Paper.Census
