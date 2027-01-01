module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_475 : 475 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 475 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_7.getD 208 ⟨0, .loop 0, 0, []⟩, steps13_sub7 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_476 : 476 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 476 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_41.getD 109 ⟨0, .loop 0, 0, []⟩, steps13_sub41 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_477 : 477 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 477 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_49.getD 41 ⟨0, .loop 0, 0, []⟩, steps13_sub49 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_478 : 478 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 478 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_9.getD 209 ⟨0, .loop 0, 0, []⟩, steps13_sub9 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_479 : 479 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 479 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_480 : 480 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 480 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_9.getD 25 ⟨0, .loop 0, 0, []⟩, steps13_sub9 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_481 : 481 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 481 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_61.getD 243 ⟨0, .loop 0, 0, []⟩, steps13_sub61 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_482 : 482 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 482 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_483 : 483 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 483 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_484 : 484 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 484 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_27.getD 206 ⟨0, .loop 0, 0, []⟩, steps13_sub27 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_485 : 485 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 485 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_486 : 486 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 486 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_487 : 487 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 487 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_49.getD 7 ⟨0, .loop 0, 0, []⟩, steps13_sub49 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_488 : 488 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 488 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_5.getD 165 ⟨0, .loop 0, 0, []⟩, steps13_sub5 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_489 : 489 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 489 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_34.getD 95 ⟨0, .loop 0, 0, []⟩, steps13_sub34 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_490 : 490 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 490 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_35.getD 123 ⟨0, .loop 0, 0, []⟩, steps13_sub35 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_491 : 491 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 491 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_36.getD 156 ⟨0, .loop 0, 0, []⟩, steps13_sub36 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_492 : 492 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 492 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_32.getD 115 ⟨0, .loop 0, 0, []⟩, steps13_sub32 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_493 : 493 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 493 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_56.getD 220 ⟨0, .loop 0, 0, []⟩, steps13_sub56 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_494 : 494 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 494 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_1.getD 160 ⟨0, .loop 0, 0, []⟩, steps13_sub1 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_495 : 495 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 495 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_44.getD 58 ⟨0, .loop 0, 0, []⟩, steps13_sub44 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_496 : 496 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 496 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_497 : 497 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 497 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_6.getD 76 ⟨0, .loop 0, 0, []⟩, steps13_sub6 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_498 : 498 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 498 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_499 : 499 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 499 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_6.getD 38 ⟨0, .loop 0, 0, []⟩, steps13_sub6 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_chunk19 : ∀ i ∈ List.range' 475 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 475 ∨ i = 476 ∨ i = 477 ∨ i = 478 ∨ i = 479 ∨ i = 480 ∨ i = 481 ∨ i = 482 ∨ i = 483 ∨ i = 484 ∨ i = 485 ∨ i = 486 ∨ i = 487 ∨ i = 488 ∨ i = 489 ∨ i = 490 ∨ i = 491 ∨ i = 492 ∨ i = 493 ∨ i = 494 ∨ i = 495 ∨ i = 496 ∨ i = 497 ∨ i = 498 ∨ i = 499 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_475, cov13_476, cov13_477, cov13_478, cov13_479, cov13_480, cov13_481, cov13_482, cov13_483, cov13_484, cov13_485, cov13_486, cov13_487, cov13_488, cov13_489, cov13_490, cov13_491, cov13_492, cov13_493, cov13_494, cov13_495, cov13_496, cov13_497, cov13_498, cov13_499]

end SymPlGH.Paper.Census
