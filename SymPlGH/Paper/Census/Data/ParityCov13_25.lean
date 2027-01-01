module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_625 : 625 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 625 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_52.getD 170 ⟨0, .loop 0, 0, []⟩, steps13_sub52 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_626 : 626 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 626 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_32.getD 228 ⟨0, .loop 0, 0, []⟩, steps13_sub32 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_627 : 627 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 627 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_59.getD 243 ⟨0, .loop 0, 0, []⟩, steps13_sub59 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_628 : 628 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 628 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_629 : 629 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 629 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_57.getD 4 ⟨0, .loop 0, 0, []⟩, steps13_sub57 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_630 : 630 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 630 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_27.getD 11 ⟨0, .loop 0, 0, []⟩, steps13_sub27 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_631 : 631 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 631 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_65.getD 202 ⟨0, .loop 0, 0, []⟩, steps13_sub65 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_632 : 632 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 632 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_37.getD 69 ⟨0, .loop 0, 0, []⟩, steps13_sub37 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_633 : 633 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 633 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_37.getD 67 ⟨0, .loop 0, 0, []⟩, steps13_sub37 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_634 : 634 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 634 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_44.getD 97 ⟨0, .loop 0, 0, []⟩, steps13_sub44 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_635 : 635 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 635 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_636 : 636 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 636 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_36.getD 117 ⟨0, .loop 0, 0, []⟩, steps13_sub36 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_637 : 637 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 637 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_46.getD 128 ⟨0, .loop 0, 0, []⟩, steps13_sub46 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_638 : 638 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 638 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_50.getD 225 ⟨0, .loop 0, 0, []⟩, steps13_sub50 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_639 : 639 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 639 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_21.getD 66 ⟨0, .loop 0, 0, []⟩, steps13_sub21 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_640 : 640 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 640 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_641 : 641 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 641 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_12.getD 225 ⟨0, .loop 0, 0, []⟩, steps13_sub12 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_642 : 642 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 642 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_643 : 643 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 643 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_5.getD 248 ⟨0, .loop 0, 0, []⟩, steps13_sub5 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_644 : 644 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 644 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_645 : 645 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 645 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_646 : 646 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 646 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_18.getD 126 ⟨0, .loop 0, 0, []⟩, steps13_sub18 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_647 : 647 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 647 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_648 : 648 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 648 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_37.getD 148 ⟨0, .loop 0, 0, []⟩, steps13_sub37 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_649 : 649 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 649 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_9.getD 55 ⟨0, .loop 0, 0, []⟩, steps13_sub9 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_chunk25 : ∀ i ∈ List.range' 625 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 625 ∨ i = 626 ∨ i = 627 ∨ i = 628 ∨ i = 629 ∨ i = 630 ∨ i = 631 ∨ i = 632 ∨ i = 633 ∨ i = 634 ∨ i = 635 ∨ i = 636 ∨ i = 637 ∨ i = 638 ∨ i = 639 ∨ i = 640 ∨ i = 641 ∨ i = 642 ∨ i = 643 ∨ i = 644 ∨ i = 645 ∨ i = 646 ∨ i = 647 ∨ i = 648 ∨ i = 649 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_625, cov13_626, cov13_627, cov13_628, cov13_629, cov13_630, cov13_631, cov13_632, cov13_633, cov13_634, cov13_635, cov13_636, cov13_637, cov13_638, cov13_639, cov13_640, cov13_641, cov13_642, cov13_643, cov13_644, cov13_645, cov13_646, cov13_647, cov13_648, cov13_649]

end SymPlGH.Paper.Census
