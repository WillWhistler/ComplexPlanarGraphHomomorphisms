module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_550 : 550 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 550 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_13.getD 208 ⟨0, .loop 0, 0, []⟩, steps13_sub13 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_551 : 551 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 551 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_0.getD 41 ⟨0, .loop 0, 0, []⟩, steps13_sub0 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_552 : 552 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 552 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_37.getD 228 ⟨0, .loop 0, 0, []⟩, steps13_sub37 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_553 : 553 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 553 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_62.getD 111 ⟨0, .loop 0, 0, []⟩, steps13_sub62 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_554 : 554 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 554 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_61.getD 95 ⟨0, .loop 0, 0, []⟩, steps13_sub61 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_555 : 555 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 555 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_556 : 556 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 556 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_34.getD 69 ⟨0, .loop 0, 0, []⟩, steps13_sub34 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_557 : 557 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 557 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_17.getD 135 ⟨0, .loop 0, 0, []⟩, steps13_sub17 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_558 : 558 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 558 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_559 : 559 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 559 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_15.getD 96 ⟨0, .loop 0, 0, []⟩, steps13_sub15 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_560 : 560 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 560 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_12.getD 45 ⟨0, .loop 0, 0, []⟩, steps13_sub12 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_561 : 561 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 561 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_562 : 562 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 562 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_54.getD 184 ⟨0, .loop 0, 0, []⟩, steps13_sub54 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_563 : 563 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 563 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_29.getD 108 ⟨0, .loop 0, 0, []⟩, steps13_sub29 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_564 : 564 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 564 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_42.getD 17 ⟨0, .loop 0, 0, []⟩, steps13_sub42 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_565 : 565 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 565 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_566 : 566 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 566 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_37.getD 104 ⟨0, .loop 0, 0, []⟩, steps13_sub37 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_567 : 567 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 567 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_568 : 568 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 568 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_3.getD 195 ⟨0, .loop 0, 0, []⟩, steps13_sub3 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_569 : 569 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 569 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_570 : 570 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 570 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_571 : 571 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 571 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_21.getD 168 ⟨0, .loop 0, 0, []⟩, steps13_sub21 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_572 : 572 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 572 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_59.getD 16 ⟨0, .loop 0, 0, []⟩, steps13_sub59 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_573 : 573 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 573 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_19.getD 68 ⟨0, .loop 0, 0, []⟩, steps13_sub19 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_574 : 574 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 574 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_chunk22 : ∀ i ∈ List.range' 550 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 550 ∨ i = 551 ∨ i = 552 ∨ i = 553 ∨ i = 554 ∨ i = 555 ∨ i = 556 ∨ i = 557 ∨ i = 558 ∨ i = 559 ∨ i = 560 ∨ i = 561 ∨ i = 562 ∨ i = 563 ∨ i = 564 ∨ i = 565 ∨ i = 566 ∨ i = 567 ∨ i = 568 ∨ i = 569 ∨ i = 570 ∨ i = 571 ∨ i = 572 ∨ i = 573 ∨ i = 574 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_550, cov13_551, cov13_552, cov13_553, cov13_554, cov13_555, cov13_556, cov13_557, cov13_558, cov13_559, cov13_560, cov13_561, cov13_562, cov13_563, cov13_564, cov13_565, cov13_566, cov13_567, cov13_568, cov13_569, cov13_570, cov13_571, cov13_572, cov13_573, cov13_574]

end SymPlGH.Paper.Census
