module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_2800 : 2800 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2800 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_53.getD 45 ⟨0, .loop 0, 0, []⟩, steps13_sub53 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2801 : 2801 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2801 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_7.getD 58 ⟨0, .loop 0, 0, []⟩, steps13_sub7 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2802 : 2802 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2802 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2803 : 2803 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2803 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_5.getD 21 ⟨0, .loop 0, 0, []⟩, steps13_sub5 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2804 : 2804 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2804 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_8.getD 72 ⟨0, .loop 0, 0, []⟩, steps13_sub8 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2805 : 2805 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2805 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_27.getD 162 ⟨0, .loop 0, 0, []⟩, steps13_sub27 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2806 : 2806 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2806 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_46.getD 103 ⟨0, .loop 0, 0, []⟩, steps13_sub46 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2807 : 2807 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2807 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_1.getD 191 ⟨0, .loop 0, 0, []⟩, steps13_sub1 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2808 : 2808 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2808 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2809 : 2809 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2809 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2810 : 2810 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2810 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_49.getD 170 ⟨0, .loop 0, 0, []⟩, steps13_sub49 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2811 : 2811 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2811 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2812 : 2812 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2812 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_38.getD 129 ⟨0, .loop 0, 0, []⟩, steps13_sub38 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2813 : 2813 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2813 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_23.getD 53 ⟨0, .loop 0, 0, []⟩, steps13_sub23 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2814 : 2814 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2814 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2815 : 2815 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2815 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2816 : 2816 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2816 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2817 : 2817 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2817 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2818 : 2818 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2818 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_17.getD 20 ⟨0, .loop 0, 0, []⟩, steps13_sub17 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2819 : 2819 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2819 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_13.getD 132 ⟨0, .loop 0, 0, []⟩, steps13_sub13 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2820 : 2820 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2820 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_42.getD 164 ⟨0, .loop 0, 0, []⟩, steps13_sub42 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2821 : 2821 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2821 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_48.getD 66 ⟨0, .loop 0, 0, []⟩, steps13_sub48 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2822 : 2822 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2822 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_4.getD 227 ⟨0, .loop 0, 0, []⟩, steps13_sub4 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2823 : 2823 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2823 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_13.getD 14 ⟨0, .loop 0, 0, []⟩, steps13_sub13 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2824 : 2824 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2824 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_9.getD 175 ⟨0, .loop 0, 0, []⟩, steps13_sub9 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_chunk112 : ∀ i ∈ List.range' 2800 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 2800 ∨ i = 2801 ∨ i = 2802 ∨ i = 2803 ∨ i = 2804 ∨ i = 2805 ∨ i = 2806 ∨ i = 2807 ∨ i = 2808 ∨ i = 2809 ∨ i = 2810 ∨ i = 2811 ∨ i = 2812 ∨ i = 2813 ∨ i = 2814 ∨ i = 2815 ∨ i = 2816 ∨ i = 2817 ∨ i = 2818 ∨ i = 2819 ∨ i = 2820 ∨ i = 2821 ∨ i = 2822 ∨ i = 2823 ∨ i = 2824 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_2800, cov13_2801, cov13_2802, cov13_2803, cov13_2804, cov13_2805, cov13_2806, cov13_2807, cov13_2808, cov13_2809, cov13_2810, cov13_2811, cov13_2812, cov13_2813, cov13_2814, cov13_2815, cov13_2816, cov13_2817, cov13_2818, cov13_2819, cov13_2820, cov13_2821, cov13_2822, cov13_2823, cov13_2824]

end SymPlGH.Paper.Census
