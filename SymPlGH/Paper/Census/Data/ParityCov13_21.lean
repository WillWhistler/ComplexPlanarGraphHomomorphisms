module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_525 : 525 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 525 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_45.getD 147 ⟨0, .loop 0, 0, []⟩, steps13_sub45 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_526 : 526 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 526 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_527 : 527 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 527 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_42.getD 211 ⟨0, .loop 0, 0, []⟩, steps13_sub42 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_528 : 528 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 528 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_33.getD 120 ⟨0, .loop 0, 0, []⟩, steps13_sub33 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_529 : 529 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 529 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_530 : 530 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 530 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_51.getD 135 ⟨0, .loop 0, 0, []⟩, steps13_sub51 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_531 : 531 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 531 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_25.getD 242 ⟨0, .loop 0, 0, []⟩, steps13_sub25 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_532 : 532 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 532 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_36.getD 119 ⟨0, .loop 0, 0, []⟩, steps13_sub36 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_533 : 533 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 533 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_534 : 534 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 534 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_46.getD 60 ⟨0, .loop 0, 0, []⟩, steps13_sub46 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_535 : 535 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 535 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_40.getD 239 ⟨0, .loop 0, 0, []⟩, steps13_sub40 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_536 : 536 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 536 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_537 : 537 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 537 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_538 : 538 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 538 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_30.getD 52 ⟨0, .loop 0, 0, []⟩, steps13_sub30 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_539 : 539 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 539 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_37.getD 25 ⟨0, .loop 0, 0, []⟩, steps13_sub37 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_540 : 540 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 540 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_8.getD 200 ⟨0, .loop 0, 0, []⟩, steps13_sub8 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_541 : 541 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 541 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_50.getD 28 ⟨0, .loop 0, 0, []⟩, steps13_sub50 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_542 : 542 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 542 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_0.getD 161 ⟨0, .loop 0, 0, []⟩, steps13_sub0 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_543 : 543 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 543 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_0.getD 122 ⟨0, .loop 0, 0, []⟩, steps13_sub0 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_544 : 544 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 544 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_0.getD 198 ⟨0, .loop 0, 0, []⟩, steps13_sub0 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_545 : 545 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 545 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_8.getD 120 ⟨0, .loop 0, 0, []⟩, steps13_sub8 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_546 : 546 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 546 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_547 : 547 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 547 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_24.getD 106 ⟨0, .loop 0, 0, []⟩, steps13_sub24 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_548 : 548 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 548 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_50.getD 231 ⟨0, .loop 0, 0, []⟩, steps13_sub50 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_549 : 549 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 549 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_17.getD 107 ⟨0, .loop 0, 0, []⟩, steps13_sub17 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_chunk21 : ∀ i ∈ List.range' 525 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 525 ∨ i = 526 ∨ i = 527 ∨ i = 528 ∨ i = 529 ∨ i = 530 ∨ i = 531 ∨ i = 532 ∨ i = 533 ∨ i = 534 ∨ i = 535 ∨ i = 536 ∨ i = 537 ∨ i = 538 ∨ i = 539 ∨ i = 540 ∨ i = 541 ∨ i = 542 ∨ i = 543 ∨ i = 544 ∨ i = 545 ∨ i = 546 ∨ i = 547 ∨ i = 548 ∨ i = 549 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_525, cov13_526, cov13_527, cov13_528, cov13_529, cov13_530, cov13_531, cov13_532, cov13_533, cov13_534, cov13_535, cov13_536, cov13_537, cov13_538, cov13_539, cov13_540, cov13_541, cov13_542, cov13_543, cov13_544, cov13_545, cov13_546, cov13_547, cov13_548, cov13_549]

end SymPlGH.Paper.Census
