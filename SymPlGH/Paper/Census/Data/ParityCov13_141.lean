module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_3525 : 3525 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3525 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_51.getD 19 ⟨0, .loop 0, 0, []⟩, steps13_sub51 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3526 : 3526 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3526 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3527 : 3527 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3527 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_39.getD 180 ⟨0, .loop 0, 0, []⟩, steps13_sub39 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3528 : 3528 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3528 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_0.getD 133 ⟨0, .loop 0, 0, []⟩, steps13_sub0 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3529 : 3529 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3529 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_30.getD 92 ⟨0, .loop 0, 0, []⟩, steps13_sub30 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3530 : 3530 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3530 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_29.getD 224 ⟨0, .loop 0, 0, []⟩, steps13_sub29 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3531 : 3531 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3531 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_34.getD 214 ⟨0, .loop 0, 0, []⟩, steps13_sub34 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3532 : 3532 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3532 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3533 : 3533 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3533 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_3.getD 231 ⟨0, .loop 0, 0, []⟩, steps13_sub3 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3534 : 3534 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3534 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_9.getD 214 ⟨0, .loop 0, 0, []⟩, steps13_sub9 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3535 : 3535 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3535 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3536 : 3536 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3536 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_25.getD 51 ⟨0, .loop 0, 0, []⟩, steps13_sub25 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3537 : 3537 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3537 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_48.getD 60 ⟨0, .loop 0, 0, []⟩, steps13_sub48 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3538 : 3538 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3538 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_38.getD 89 ⟨0, .loop 0, 0, []⟩, steps13_sub38 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3539 : 3539 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3539 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_32.getD 224 ⟨0, .loop 0, 0, []⟩, steps13_sub32 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3540 : 3540 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3540 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_20.getD 91 ⟨0, .loop 0, 0, []⟩, steps13_sub20 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3541 : 3541 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3541 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3542 : 3542 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3542 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_66.getD 134 ⟨0, .loop 0, 0, []⟩, steps13_sub66 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3543 : 3543 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3543 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3544 : 3544 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3544 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_23.getD 42 ⟨0, .loop 0, 0, []⟩, steps13_sub23 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3545 : 3545 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3545 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_4.getD 102 ⟨0, .loop 0, 0, []⟩, steps13_sub4 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3546 : 3546 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3546 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_16.getD 85 ⟨0, .loop 0, 0, []⟩, steps13_sub16 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3547 : 3547 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3547 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_12.getD 47 ⟨0, .loop 0, 0, []⟩, steps13_sub12 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3548 : 3548 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3548 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_6.getD 80 ⟨0, .loop 0, 0, []⟩, steps13_sub6 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3549 : 3549 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3549 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_36.getD 0 ⟨0, .loop 0, 0, []⟩, steps13_sub36 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_chunk141 : ∀ i ∈ List.range' 3525 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 3525 ∨ i = 3526 ∨ i = 3527 ∨ i = 3528 ∨ i = 3529 ∨ i = 3530 ∨ i = 3531 ∨ i = 3532 ∨ i = 3533 ∨ i = 3534 ∨ i = 3535 ∨ i = 3536 ∨ i = 3537 ∨ i = 3538 ∨ i = 3539 ∨ i = 3540 ∨ i = 3541 ∨ i = 3542 ∨ i = 3543 ∨ i = 3544 ∨ i = 3545 ∨ i = 3546 ∨ i = 3547 ∨ i = 3548 ∨ i = 3549 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_3525, cov13_3526, cov13_3527, cov13_3528, cov13_3529, cov13_3530, cov13_3531, cov13_3532, cov13_3533, cov13_3534, cov13_3535, cov13_3536, cov13_3537, cov13_3538, cov13_3539, cov13_3540, cov13_3541, cov13_3542, cov13_3543, cov13_3544, cov13_3545, cov13_3546, cov13_3547, cov13_3548, cov13_3549]

end SymPlGH.Paper.Census
