module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_650 : 650 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 650 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_1.getD 235 ⟨0, .loop 0, 0, []⟩, steps13_sub1 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_651 : 651 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 651 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_39.getD 224 ⟨0, .loop 0, 0, []⟩, steps13_sub39 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_652 : 652 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 652 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_51.getD 98 ⟨0, .loop 0, 0, []⟩, steps13_sub51 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_653 : 653 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 653 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_654 : 654 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 654 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_6.getD 230 ⟨0, .loop 0, 0, []⟩, steps13_sub6 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_655 : 655 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 655 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_656 : 656 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 656 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_9.getD 24 ⟨0, .loop 0, 0, []⟩, steps13_sub9 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_657 : 657 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 657 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_38.getD 231 ⟨0, .loop 0, 0, []⟩, steps13_sub38 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_658 : 658 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 658 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_40.getD 168 ⟨0, .loop 0, 0, []⟩, steps13_sub40 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_659 : 659 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 659 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_18.getD 5 ⟨0, .loop 0, 0, []⟩, steps13_sub18 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_660 : 660 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 660 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_50.getD 64 ⟨0, .loop 0, 0, []⟩, steps13_sub50 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_661 : 661 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 661 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_9.getD 62 ⟨0, .loop 0, 0, []⟩, steps13_sub9 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_662 : 662 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 662 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_663 : 663 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 663 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_18.getD 127 ⟨0, .loop 0, 0, []⟩, steps13_sub18 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_664 : 664 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 664 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_37.getD 145 ⟨0, .loop 0, 0, []⟩, steps13_sub37 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_665 : 665 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 665 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_4.getD 147 ⟨0, .loop 0, 0, []⟩, steps13_sub4 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_666 : 666 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 666 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_14.getD 191 ⟨0, .loop 0, 0, []⟩, steps13_sub14 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_667 : 667 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 667 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_25.getD 7 ⟨0, .loop 0, 0, []⟩, steps13_sub25 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_668 : 668 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 668 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_27.getD 204 ⟨0, .loop 0, 0, []⟩, steps13_sub27 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_669 : 669 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 669 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_35.getD 7 ⟨0, .loop 0, 0, []⟩, steps13_sub35 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_670 : 670 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 670 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_2.getD 202 ⟨0, .loop 0, 0, []⟩, steps13_sub2 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_671 : 671 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 671 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_21.getD 220 ⟨0, .loop 0, 0, []⟩, steps13_sub21 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_672 : 672 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 672 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_34.getD 143 ⟨0, .loop 0, 0, []⟩, steps13_sub34 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_673 : 673 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 673 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_3.getD 151 ⟨0, .loop 0, 0, []⟩, steps13_sub3 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_674 : 674 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 674 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_chunk26 : ∀ i ∈ List.range' 650 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 650 ∨ i = 651 ∨ i = 652 ∨ i = 653 ∨ i = 654 ∨ i = 655 ∨ i = 656 ∨ i = 657 ∨ i = 658 ∨ i = 659 ∨ i = 660 ∨ i = 661 ∨ i = 662 ∨ i = 663 ∨ i = 664 ∨ i = 665 ∨ i = 666 ∨ i = 667 ∨ i = 668 ∨ i = 669 ∨ i = 670 ∨ i = 671 ∨ i = 672 ∨ i = 673 ∨ i = 674 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_650, cov13_651, cov13_652, cov13_653, cov13_654, cov13_655, cov13_656, cov13_657, cov13_658, cov13_659, cov13_660, cov13_661, cov13_662, cov13_663, cov13_664, cov13_665, cov13_666, cov13_667, cov13_668, cov13_669, cov13_670, cov13_671, cov13_672, cov13_673, cov13_674]

end SymPlGH.Paper.Census
