module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_3550 : 3550 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3550 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_60.getD 155 ⟨0, .loop 0, 0, []⟩, steps13_sub60 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3551 : 3551 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3551 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_23.getD 243 ⟨0, .loop 0, 0, []⟩, steps13_sub23 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3552 : 3552 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3552 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_45.getD 158 ⟨0, .loop 0, 0, []⟩, steps13_sub45 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3553 : 3553 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3553 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_66.getD 179 ⟨0, .loop 0, 0, []⟩, steps13_sub66 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3554 : 3554 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3554 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_11.getD 50 ⟨0, .loop 0, 0, []⟩, steps13_sub11 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3555 : 3555 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3555 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_32.getD 187 ⟨0, .loop 0, 0, []⟩, steps13_sub32 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3556 : 3556 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3556 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_38.getD 242 ⟨0, .loop 0, 0, []⟩, steps13_sub38 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3557 : 3557 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3557 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3558 : 3558 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3558 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_45.getD 196 ⟨0, .loop 0, 0, []⟩, steps13_sub45 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3559 : 3559 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3559 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_31.getD 126 ⟨0, .loop 0, 0, []⟩, steps13_sub31 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3560 : 3560 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3560 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_11.getD 14 ⟨0, .loop 0, 0, []⟩, steps13_sub11 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3561 : 3561 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3561 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_32.getD 40 ⟨0, .loop 0, 0, []⟩, steps13_sub32 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3562 : 3562 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3562 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_20.getD 89 ⟨0, .loop 0, 0, []⟩, steps13_sub20 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3563 : 3563 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3563 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_2.getD 164 ⟨0, .loop 0, 0, []⟩, steps13_sub2 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3564 : 3564 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3564 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3565 : 3565 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3565 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_64.getD 226 ⟨0, .loop 0, 0, []⟩, steps13_sub64 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3566 : 3566 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3566 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_11.getD 209 ⟨0, .loop 0, 0, []⟩, steps13_sub11 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3567 : 3567 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3567 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_49.getD 3 ⟨0, .loop 0, 0, []⟩, steps13_sub49 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3568 : 3568 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3568 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_66.getD 148 ⟨0, .loop 0, 0, []⟩, steps13_sub66 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3569 : 3569 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3569 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_23.getD 87 ⟨0, .loop 0, 0, []⟩, steps13_sub23 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3570 : 3570 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3570 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_64.getD 1 ⟨0, .loop 0, 0, []⟩, steps13_sub64 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3571 : 3571 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3571 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_6.getD 44 ⟨0, .loop 0, 0, []⟩, steps13_sub6 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3572 : 3572 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3572 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3573 : 3573 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3573 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3574 : 3574 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3574 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_chunk142 : ∀ i ∈ List.range' 3550 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 3550 ∨ i = 3551 ∨ i = 3552 ∨ i = 3553 ∨ i = 3554 ∨ i = 3555 ∨ i = 3556 ∨ i = 3557 ∨ i = 3558 ∨ i = 3559 ∨ i = 3560 ∨ i = 3561 ∨ i = 3562 ∨ i = 3563 ∨ i = 3564 ∨ i = 3565 ∨ i = 3566 ∨ i = 3567 ∨ i = 3568 ∨ i = 3569 ∨ i = 3570 ∨ i = 3571 ∨ i = 3572 ∨ i = 3573 ∨ i = 3574 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_3550, cov13_3551, cov13_3552, cov13_3553, cov13_3554, cov13_3555, cov13_3556, cov13_3557, cov13_3558, cov13_3559, cov13_3560, cov13_3561, cov13_3562, cov13_3563, cov13_3564, cov13_3565, cov13_3566, cov13_3567, cov13_3568, cov13_3569, cov13_3570, cov13_3571, cov13_3572, cov13_3573, cov13_3574]

end SymPlGH.Paper.Census
