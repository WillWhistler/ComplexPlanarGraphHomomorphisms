module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_2875 : 2875 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2875 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2876 : 2876 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2876 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_8.getD 121 ⟨0, .loop 0, 0, []⟩, steps13_sub8 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2877 : 2877 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2877 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2878 : 2878 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2878 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2879 : 2879 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2879 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_44.getD 128 ⟨0, .loop 0, 0, []⟩, steps13_sub44 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2880 : 2880 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2880 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_4.getD 193 ⟨0, .loop 0, 0, []⟩, steps13_sub4 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2881 : 2881 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2881 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2882 : 2882 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2882 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_59.getD 48 ⟨0, .loop 0, 0, []⟩, steps13_sub59 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2883 : 2883 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2883 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_38.getD 50 ⟨0, .loop 0, 0, []⟩, steps13_sub38 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2884 : 2884 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2884 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_50.getD 195 ⟨0, .loop 0, 0, []⟩, steps13_sub50 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2885 : 2885 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2885 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2886 : 2886 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2886 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_24.getD 223 ⟨0, .loop 0, 0, []⟩, steps13_sub24 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2887 : 2887 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2887 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2888 : 2888 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2888 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2889 : 2889 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2889 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_68.getD 206 ⟨0, .loop 0, 0, []⟩, steps13_sub68 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2890 : 2890 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2890 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_1.getD 221 ⟨0, .loop 0, 0, []⟩, steps13_sub1 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2891 : 2891 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2891 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_55.getD 40 ⟨0, .loop 0, 0, []⟩, steps13_sub55 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2892 : 2892 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2892 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2893 : 2893 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2893 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_17.getD 28 ⟨0, .loop 0, 0, []⟩, steps13_sub17 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2894 : 2894 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2894 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2895 : 2895 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2895 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_16.getD 194 ⟨0, .loop 0, 0, []⟩, steps13_sub16 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2896 : 2896 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2896 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_5.getD 83 ⟨0, .loop 0, 0, []⟩, steps13_sub5 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2897 : 2897 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2897 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_65.getD 209 ⟨0, .loop 0, 0, []⟩, steps13_sub65 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2898 : 2898 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2898 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_24.getD 69 ⟨0, .loop 0, 0, []⟩, steps13_sub24 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2899 : 2899 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2899 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_chunk115 : ∀ i ∈ List.range' 2875 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 2875 ∨ i = 2876 ∨ i = 2877 ∨ i = 2878 ∨ i = 2879 ∨ i = 2880 ∨ i = 2881 ∨ i = 2882 ∨ i = 2883 ∨ i = 2884 ∨ i = 2885 ∨ i = 2886 ∨ i = 2887 ∨ i = 2888 ∨ i = 2889 ∨ i = 2890 ∨ i = 2891 ∨ i = 2892 ∨ i = 2893 ∨ i = 2894 ∨ i = 2895 ∨ i = 2896 ∨ i = 2897 ∨ i = 2898 ∨ i = 2899 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_2875, cov13_2876, cov13_2877, cov13_2878, cov13_2879, cov13_2880, cov13_2881, cov13_2882, cov13_2883, cov13_2884, cov13_2885, cov13_2886, cov13_2887, cov13_2888, cov13_2889, cov13_2890, cov13_2891, cov13_2892, cov13_2893, cov13_2894, cov13_2895, cov13_2896, cov13_2897, cov13_2898, cov13_2899]

end SymPlGH.Paper.Census
