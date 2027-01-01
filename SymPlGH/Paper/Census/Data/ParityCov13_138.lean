module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_3450 : 3450 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3450 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_2.getD 159 ⟨0, .loop 0, 0, []⟩, steps13_sub2 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3451 : 3451 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3451 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_59.getD 126 ⟨0, .loop 0, 0, []⟩, steps13_sub59 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3452 : 3452 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3452 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_45.getD 156 ⟨0, .loop 0, 0, []⟩, steps13_sub45 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3453 : 3453 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3453 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_31.getD 211 ⟨0, .loop 0, 0, []⟩, steps13_sub31 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3454 : 3454 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3454 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_66.getD 143 ⟨0, .loop 0, 0, []⟩, steps13_sub66 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3455 : 3455 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3455 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_29.getD 69 ⟨0, .loop 0, 0, []⟩, steps13_sub29 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3456 : 3456 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3456 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_64.getD 79 ⟨0, .loop 0, 0, []⟩, steps13_sub64 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3457 : 3457 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3457 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_66.getD 137 ⟨0, .loop 0, 0, []⟩, steps13_sub66 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3458 : 3458 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3458 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3459 : 3459 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3459 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3460 : 3460 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3460 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_1.getD 120 ⟨0, .loop 0, 0, []⟩, steps13_sub1 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3461 : 3461 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3461 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_51.getD 12 ⟨0, .loop 0, 0, []⟩, steps13_sub51 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3462 : 3462 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3462 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_55.getD 240 ⟨0, .loop 0, 0, []⟩, steps13_sub55 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3463 : 3463 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3463 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_63.getD 208 ⟨0, .loop 0, 0, []⟩, steps13_sub63 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3464 : 3464 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3464 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3465 : 3465 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3465 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_19.getD 187 ⟨0, .loop 0, 0, []⟩, steps13_sub19 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3466 : 3466 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3466 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_41.getD 40 ⟨0, .loop 0, 0, []⟩, steps13_sub41 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3467 : 3467 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3467 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_37.getD 136 ⟨0, .loop 0, 0, []⟩, steps13_sub37 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3468 : 3468 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3468 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_41.getD 148 ⟨0, .loop 0, 0, []⟩, steps13_sub41 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3469 : 3469 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3469 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_46.getD 51 ⟨0, .loop 0, 0, []⟩, steps13_sub46 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3470 : 3470 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3470 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_15.getD 18 ⟨0, .loop 0, 0, []⟩, steps13_sub15 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3471 : 3471 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3471 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_13.getD 142 ⟨0, .loop 0, 0, []⟩, steps13_sub13 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3472 : 3472 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3472 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_48.getD 71 ⟨0, .loop 0, 0, []⟩, steps13_sub48 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3473 : 3473 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3473 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3474 : 3474 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3474 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_8.getD 198 ⟨0, .loop 0, 0, []⟩, steps13_sub8 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_chunk138 : ∀ i ∈ List.range' 3450 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 3450 ∨ i = 3451 ∨ i = 3452 ∨ i = 3453 ∨ i = 3454 ∨ i = 3455 ∨ i = 3456 ∨ i = 3457 ∨ i = 3458 ∨ i = 3459 ∨ i = 3460 ∨ i = 3461 ∨ i = 3462 ∨ i = 3463 ∨ i = 3464 ∨ i = 3465 ∨ i = 3466 ∨ i = 3467 ∨ i = 3468 ∨ i = 3469 ∨ i = 3470 ∨ i = 3471 ∨ i = 3472 ∨ i = 3473 ∨ i = 3474 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_3450, cov13_3451, cov13_3452, cov13_3453, cov13_3454, cov13_3455, cov13_3456, cov13_3457, cov13_3458, cov13_3459, cov13_3460, cov13_3461, cov13_3462, cov13_3463, cov13_3464, cov13_3465, cov13_3466, cov13_3467, cov13_3468, cov13_3469, cov13_3470, cov13_3471, cov13_3472, cov13_3473, cov13_3474]

end SymPlGH.Paper.Census
