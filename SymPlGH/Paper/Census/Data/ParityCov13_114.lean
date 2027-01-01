module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_2850 : 2850 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2850 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2851 : 2851 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2851 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_23.getD 11 ⟨0, .loop 0, 0, []⟩, steps13_sub23 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2852 : 2852 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2852 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_25.getD 89 ⟨0, .loop 0, 0, []⟩, steps13_sub25 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2853 : 2853 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2853 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2854 : 2854 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2854 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2855 : 2855 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2855 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_0.getD 53 ⟨0, .loop 0, 0, []⟩, steps13_sub0 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2856 : 2856 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2856 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_27.getD 122 ⟨0, .loop 0, 0, []⟩, steps13_sub27 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2857 : 2857 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2857 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_19.getD 67 ⟨0, .loop 0, 0, []⟩, steps13_sub19 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2858 : 2858 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2858 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_41.getD 191 ⟨0, .loop 0, 0, []⟩, steps13_sub41 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2859 : 2859 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2859 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_34.getD 106 ⟨0, .loop 0, 0, []⟩, steps13_sub34 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2860 : 2860 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2860 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_8.getD 152 ⟨0, .loop 0, 0, []⟩, steps13_sub8 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2861 : 2861 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2861 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_17.getD 146 ⟨0, .loop 0, 0, []⟩, steps13_sub17 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2862 : 2862 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2862 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_13.getD 209 ⟨0, .loop 0, 0, []⟩, steps13_sub13 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2863 : 2863 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2863 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_36.getD 237 ⟨0, .loop 0, 0, []⟩, steps13_sub36 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2864 : 2864 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2864 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2865 : 2865 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2865 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2866 : 2866 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2866 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2867 : 2867 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2867 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_40.getD 198 ⟨0, .loop 0, 0, []⟩, steps13_sub40 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2868 : 2868 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2868 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2869 : 2869 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2869 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_40.getD 238 ⟨0, .loop 0, 0, []⟩, steps13_sub40 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2870 : 2870 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2870 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_14.getD 123 ⟨0, .loop 0, 0, []⟩, steps13_sub14 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2871 : 2871 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2871 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_41.getD 187 ⟨0, .loop 0, 0, []⟩, steps13_sub41 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2872 : 2872 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2872 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_51.getD 137 ⟨0, .loop 0, 0, []⟩, steps13_sub51 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2873 : 2873 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2873 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2874 : 2874 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2874 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_chunk114 : ∀ i ∈ List.range' 2850 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 2850 ∨ i = 2851 ∨ i = 2852 ∨ i = 2853 ∨ i = 2854 ∨ i = 2855 ∨ i = 2856 ∨ i = 2857 ∨ i = 2858 ∨ i = 2859 ∨ i = 2860 ∨ i = 2861 ∨ i = 2862 ∨ i = 2863 ∨ i = 2864 ∨ i = 2865 ∨ i = 2866 ∨ i = 2867 ∨ i = 2868 ∨ i = 2869 ∨ i = 2870 ∨ i = 2871 ∨ i = 2872 ∨ i = 2873 ∨ i = 2874 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_2850, cov13_2851, cov13_2852, cov13_2853, cov13_2854, cov13_2855, cov13_2856, cov13_2857, cov13_2858, cov13_2859, cov13_2860, cov13_2861, cov13_2862, cov13_2863, cov13_2864, cov13_2865, cov13_2866, cov13_2867, cov13_2868, cov13_2869, cov13_2870, cov13_2871, cov13_2872, cov13_2873, cov13_2874]

end SymPlGH.Paper.Census
