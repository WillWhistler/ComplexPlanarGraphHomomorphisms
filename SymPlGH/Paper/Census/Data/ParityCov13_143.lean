module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_3575 : 3575 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3575 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_9.getD 92 ⟨0, .loop 0, 0, []⟩, steps13_sub9 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3576 : 3576 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3576 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3577 : 3577 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3577 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_24.getD 73 ⟨0, .loop 0, 0, []⟩, steps13_sub24 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3578 : 3578 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3578 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_67.getD 188 ⟨0, .loop 0, 0, []⟩, steps13_sub67 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3579 : 3579 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3579 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3580 : 3580 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3580 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3581 : 3581 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3581 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_25.getD 17 ⟨0, .loop 0, 0, []⟩, steps13_sub25 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3582 : 3582 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3582 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_4.getD 99 ⟨0, .loop 0, 0, []⟩, steps13_sub4 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3583 : 3583 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3583 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_10.getD 195 ⟨0, .loop 0, 0, []⟩, steps13_sub10 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3584 : 3584 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3584 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3585 : 3585 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3585 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3586 : 3586 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3586 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3587 : 3587 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3587 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_6.getD 148 ⟨0, .loop 0, 0, []⟩, steps13_sub6 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3588 : 3588 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3588 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_23.getD 56 ⟨0, .loop 0, 0, []⟩, steps13_sub23 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3589 : 3589 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3589 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_3.getD 197 ⟨0, .loop 0, 0, []⟩, steps13_sub3 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3590 : 3590 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3590 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3591 : 3591 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3591 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_47.getD 115 ⟨0, .loop 0, 0, []⟩, steps13_sub47 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3592 : 3592 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3592 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_10.getD 228 ⟨0, .loop 0, 0, []⟩, steps13_sub10 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3593 : 3593 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3593 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_5.getD 120 ⟨0, .loop 0, 0, []⟩, steps13_sub5 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3594 : 3594 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3594 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_54.getD 63 ⟨0, .loop 0, 0, []⟩, steps13_sub54 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3595 : 3595 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3595 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_56.getD 181 ⟨0, .loop 0, 0, []⟩, steps13_sub56 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3596 : 3596 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3596 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_20.getD 84 ⟨0, .loop 0, 0, []⟩, steps13_sub20 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3597 : 3597 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3597 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_12.getD 49 ⟨0, .loop 0, 0, []⟩, steps13_sub12 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3598 : 3598 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3598 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_24.getD 230 ⟨0, .loop 0, 0, []⟩, steps13_sub24 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3599 : 3599 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3599 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_15.getD 29 ⟨0, .loop 0, 0, []⟩, steps13_sub15 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_chunk143 : ∀ i ∈ List.range' 3575 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 3575 ∨ i = 3576 ∨ i = 3577 ∨ i = 3578 ∨ i = 3579 ∨ i = 3580 ∨ i = 3581 ∨ i = 3582 ∨ i = 3583 ∨ i = 3584 ∨ i = 3585 ∨ i = 3586 ∨ i = 3587 ∨ i = 3588 ∨ i = 3589 ∨ i = 3590 ∨ i = 3591 ∨ i = 3592 ∨ i = 3593 ∨ i = 3594 ∨ i = 3595 ∨ i = 3596 ∨ i = 3597 ∨ i = 3598 ∨ i = 3599 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_3575, cov13_3576, cov13_3577, cov13_3578, cov13_3579, cov13_3580, cov13_3581, cov13_3582, cov13_3583, cov13_3584, cov13_3585, cov13_3586, cov13_3587, cov13_3588, cov13_3589, cov13_3590, cov13_3591, cov13_3592, cov13_3593, cov13_3594, cov13_3595, cov13_3596, cov13_3597, cov13_3598, cov13_3599]

end SymPlGH.Paper.Census
