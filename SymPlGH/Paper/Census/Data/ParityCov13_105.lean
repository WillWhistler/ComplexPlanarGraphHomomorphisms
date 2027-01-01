module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_2625 : 2625 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2625 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_27.getD 133 ⟨0, .loop 0, 0, []⟩, steps13_sub27 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2626 : 2626 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2626 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_36.getD 190 ⟨0, .loop 0, 0, []⟩, steps13_sub36 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2627 : 2627 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2627 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_50.getD 115 ⟨0, .loop 0, 0, []⟩, steps13_sub50 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2628 : 2628 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2628 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_46.getD 96 ⟨0, .loop 0, 0, []⟩, steps13_sub46 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2629 : 2629 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2629 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_0.getD 14 ⟨0, .loop 0, 0, []⟩, steps13_sub0 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2630 : 2630 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2630 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_23.getD 237 ⟨0, .loop 0, 0, []⟩, steps13_sub23 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2631 : 2631 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2631 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_38.getD 230 ⟨0, .loop 0, 0, []⟩, steps13_sub38 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2632 : 2632 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2632 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_40.getD 9 ⟨0, .loop 0, 0, []⟩, steps13_sub40 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2633 : 2633 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2633 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_61.getD 53 ⟨0, .loop 0, 0, []⟩, steps13_sub61 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2634 : 2634 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2634 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_16.getD 127 ⟨0, .loop 0, 0, []⟩, steps13_sub16 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2635 : 2635 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2635 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_51.getD 204 ⟨0, .loop 0, 0, []⟩, steps13_sub51 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2636 : 2636 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2636 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2637 : 2637 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2637 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_51.getD 240 ⟨0, .loop 0, 0, []⟩, steps13_sub51 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2638 : 2638 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2638 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_67.getD 113 ⟨0, .loop 0, 0, []⟩, steps13_sub67 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2639 : 2639 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2639 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_4.getD 108 ⟨0, .loop 0, 0, []⟩, steps13_sub4 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2640 : 2640 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2640 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2641 : 2641 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2641 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_27.getD 194 ⟨0, .loop 0, 0, []⟩, steps13_sub27 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2642 : 2642 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2642 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_68.getD 12 ⟨0, .loop 0, 0, []⟩, steps13_sub68 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2643 : 2643 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2643 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_53.getD 156 ⟨0, .loop 0, 0, []⟩, steps13_sub53 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2644 : 2644 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2644 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_45.getD 186 ⟨0, .loop 0, 0, []⟩, steps13_sub45 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2645 : 2645 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2645 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_45.getD 224 ⟨0, .loop 0, 0, []⟩, steps13_sub45 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2646 : 2646 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2646 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2647 : 2647 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2647 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_29.getD 111 ⟨0, .loop 0, 0, []⟩, steps13_sub29 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2648 : 2648 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2648 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_41.getD 153 ⟨0, .loop 0, 0, []⟩, steps13_sub41 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2649 : 2649 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2649 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_chunk105 : ∀ i ∈ List.range' 2625 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 2625 ∨ i = 2626 ∨ i = 2627 ∨ i = 2628 ∨ i = 2629 ∨ i = 2630 ∨ i = 2631 ∨ i = 2632 ∨ i = 2633 ∨ i = 2634 ∨ i = 2635 ∨ i = 2636 ∨ i = 2637 ∨ i = 2638 ∨ i = 2639 ∨ i = 2640 ∨ i = 2641 ∨ i = 2642 ∨ i = 2643 ∨ i = 2644 ∨ i = 2645 ∨ i = 2646 ∨ i = 2647 ∨ i = 2648 ∨ i = 2649 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_2625, cov13_2626, cov13_2627, cov13_2628, cov13_2629, cov13_2630, cov13_2631, cov13_2632, cov13_2633, cov13_2634, cov13_2635, cov13_2636, cov13_2637, cov13_2638, cov13_2639, cov13_2640, cov13_2641, cov13_2642, cov13_2643, cov13_2644, cov13_2645, cov13_2646, cov13_2647, cov13_2648, cov13_2649]

end SymPlGH.Paper.Census
