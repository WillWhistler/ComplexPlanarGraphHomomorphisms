module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_575 : 575 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 575 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_62.getD 31 ⟨0, .loop 0, 0, []⟩, steps13_sub62 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_576 : 576 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 576 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_20.getD 196 ⟨0, .loop 0, 0, []⟩, steps13_sub20 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_577 : 577 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 577 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_2.getD 91 ⟨0, .loop 0, 0, []⟩, steps13_sub2 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_578 : 578 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 578 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_2.getD 57 ⟨0, .loop 0, 0, []⟩, steps13_sub2 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_579 : 579 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 579 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_6.getD 8 ⟨0, .loop 0, 0, []⟩, steps13_sub6 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_580 : 580 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 580 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_33.getD 194 ⟨0, .loop 0, 0, []⟩, steps13_sub33 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_581 : 581 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 581 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_67.getD 227 ⟨0, .loop 0, 0, []⟩, steps13_sub67 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_582 : 582 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 582 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_55.getD 43 ⟨0, .loop 0, 0, []⟩, steps13_sub55 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_583 : 583 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 583 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_46.getD 99 ⟨0, .loop 0, 0, []⟩, steps13_sub46 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_584 : 584 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 584 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_23.getD 10 ⟨0, .loop 0, 0, []⟩, steps13_sub23 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_585 : 585 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 585 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_57.getD 122 ⟨0, .loop 0, 0, []⟩, steps13_sub57 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_586 : 586 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 586 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_587 : 587 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 587 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_13.getD 175 ⟨0, .loop 0, 0, []⟩, steps13_sub13 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_588 : 588 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 588 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_14.getD 34 ⟨0, .loop 0, 0, []⟩, steps13_sub14 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_589 : 589 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 589 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_27.getD 84 ⟨0, .loop 0, 0, []⟩, steps13_sub27 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_590 : 590 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 590 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_31.getD 154 ⟨0, .loop 0, 0, []⟩, steps13_sub31 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_591 : 591 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 591 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_20.getD 17 ⟨0, .loop 0, 0, []⟩, steps13_sub20 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_592 : 592 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 592 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_57.getD 15 ⟨0, .loop 0, 0, []⟩, steps13_sub57 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_593 : 593 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 593 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_594 : 594 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 594 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_11.getD 213 ⟨0, .loop 0, 0, []⟩, steps13_sub11 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_595 : 595 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 595 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_41.getD 230 ⟨0, .loop 0, 0, []⟩, steps13_sub41 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_596 : 596 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 596 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_19.getD 71 ⟨0, .loop 0, 0, []⟩, steps13_sub19 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_597 : 597 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 597 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_45.getD 64 ⟨0, .loop 0, 0, []⟩, steps13_sub45 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_598 : 598 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 598 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_30.getD 94 ⟨0, .loop 0, 0, []⟩, steps13_sub30 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_599 : 599 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 599 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_8.getD 122 ⟨0, .loop 0, 0, []⟩, steps13_sub8 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_chunk23 : ∀ i ∈ List.range' 575 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 575 ∨ i = 576 ∨ i = 577 ∨ i = 578 ∨ i = 579 ∨ i = 580 ∨ i = 581 ∨ i = 582 ∨ i = 583 ∨ i = 584 ∨ i = 585 ∨ i = 586 ∨ i = 587 ∨ i = 588 ∨ i = 589 ∨ i = 590 ∨ i = 591 ∨ i = 592 ∨ i = 593 ∨ i = 594 ∨ i = 595 ∨ i = 596 ∨ i = 597 ∨ i = 598 ∨ i = 599 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_575, cov13_576, cov13_577, cov13_578, cov13_579, cov13_580, cov13_581, cov13_582, cov13_583, cov13_584, cov13_585, cov13_586, cov13_587, cov13_588, cov13_589, cov13_590, cov13_591, cov13_592, cov13_593, cov13_594, cov13_595, cov13_596, cov13_597, cov13_598, cov13_599]

end SymPlGH.Paper.Census
