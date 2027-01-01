module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_2825 : 2825 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2825 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_14.getD 35 ⟨0, .loop 0, 0, []⟩, steps13_sub14 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2826 : 2826 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2826 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_59.getD 249 ⟨0, .loop 0, 0, []⟩, steps13_sub59 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2827 : 2827 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2827 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_22.getD 4 ⟨0, .loop 0, 0, []⟩, steps13_sub22 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2828 : 2828 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2828 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_3.getD 35 ⟨0, .loop 0, 0, []⟩, steps13_sub3 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2829 : 2829 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2829 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_14.getD 126 ⟨0, .loop 0, 0, []⟩, steps13_sub14 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2830 : 2830 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2830 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_26.getD 30 ⟨0, .loop 0, 0, []⟩, steps13_sub26 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2831 : 2831 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2831 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_7.getD 91 ⟨0, .loop 0, 0, []⟩, steps13_sub7 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2832 : 2832 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2832 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_48.getD 68 ⟨0, .loop 0, 0, []⟩, steps13_sub48 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2833 : 2833 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2833 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2834 : 2834 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2834 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2835 : 2835 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2835 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_70.getD 128 ⟨0, .loop 0, 0, []⟩, steps13_sub70 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2836 : 2836 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2836 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2837 : 2837 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2837 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2838 : 2838 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2838 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_2.getD 204 ⟨0, .loop 0, 0, []⟩, steps13_sub2 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2839 : 2839 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2839 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2840 : 2840 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2840 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2841 : 2841 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2841 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_27.getD 4 ⟨0, .loop 0, 0, []⟩, steps13_sub27 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2842 : 2842 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2842 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_15.getD 177 ⟨0, .loop 0, 0, []⟩, steps13_sub15 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2843 : 2843 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2843 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2844 : 2844 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2844 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_47.getD 158 ⟨0, .loop 0, 0, []⟩, steps13_sub47 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2845 : 2845 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2845 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_2.getD 126 ⟨0, .loop 0, 0, []⟩, steps13_sub2 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2846 : 2846 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2846 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_6.getD 223 ⟨0, .loop 0, 0, []⟩, steps13_sub6 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2847 : 2847 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2847 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2848 : 2848 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2848 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_54.getD 19 ⟨0, .loop 0, 0, []⟩, steps13_sub54 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2849 : 2849 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2849 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_chunk113 : ∀ i ∈ List.range' 2825 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 2825 ∨ i = 2826 ∨ i = 2827 ∨ i = 2828 ∨ i = 2829 ∨ i = 2830 ∨ i = 2831 ∨ i = 2832 ∨ i = 2833 ∨ i = 2834 ∨ i = 2835 ∨ i = 2836 ∨ i = 2837 ∨ i = 2838 ∨ i = 2839 ∨ i = 2840 ∨ i = 2841 ∨ i = 2842 ∨ i = 2843 ∨ i = 2844 ∨ i = 2845 ∨ i = 2846 ∨ i = 2847 ∨ i = 2848 ∨ i = 2849 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_2825, cov13_2826, cov13_2827, cov13_2828, cov13_2829, cov13_2830, cov13_2831, cov13_2832, cov13_2833, cov13_2834, cov13_2835, cov13_2836, cov13_2837, cov13_2838, cov13_2839, cov13_2840, cov13_2841, cov13_2842, cov13_2843, cov13_2844, cov13_2845, cov13_2846, cov13_2847, cov13_2848, cov13_2849]

end SymPlGH.Paper.Census
