module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_3900 : 3900 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3900 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3901 : 3901 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3901 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3902 : 3902 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3902 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_58.getD 235 ⟨0, .loop 0, 0, []⟩, steps13_sub58 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3903 : 3903 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3903 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_63.getD 209 ⟨0, .loop 0, 0, []⟩, steps13_sub63 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3904 : 3904 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3904 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3905 : 3905 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3905 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3906 : 3906 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3906 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_32.getD 190 ⟨0, .loop 0, 0, []⟩, steps13_sub32 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3907 : 3907 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3907 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3908 : 3908 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3908 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_16.getD 243 ⟨0, .loop 0, 0, []⟩, steps13_sub16 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3909 : 3909 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3909 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_65.getD 82 ⟨0, .loop 0, 0, []⟩, steps13_sub65 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3910 : 3910 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3910 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3911 : 3911 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3911 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3912 : 3912 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3912 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_22.getD 39 ⟨0, .loop 0, 0, []⟩, steps13_sub22 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3913 : 3913 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3913 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_56.getD 184 ⟨0, .loop 0, 0, []⟩, steps13_sub56 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3914 : 3914 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3914 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_53.getD 118 ⟨0, .loop 0, 0, []⟩, steps13_sub53 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3915 : 3915 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3915 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_2.getD 127 ⟨0, .loop 0, 0, []⟩, steps13_sub2 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3916 : 3916 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3916 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_64.getD 144 ⟨0, .loop 0, 0, []⟩, steps13_sub64 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3917 : 3917 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3917 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_64.getD 182 ⟨0, .loop 0, 0, []⟩, steps13_sub64 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3918 : 3918 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3918 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3919 : 3919 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3919 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3920 : 3920 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3920 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_10.getD 157 ⟨0, .loop 0, 0, []⟩, steps13_sub10 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3921 : 3921 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3921 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3922 : 3922 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3922 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_26.getD 181 ⟨0, .loop 0, 0, []⟩, steps13_sub26 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3923 : 3923 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3923 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3924 : 3924 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3924 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_chunk156 : ∀ i ∈ List.range' 3900 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 3900 ∨ i = 3901 ∨ i = 3902 ∨ i = 3903 ∨ i = 3904 ∨ i = 3905 ∨ i = 3906 ∨ i = 3907 ∨ i = 3908 ∨ i = 3909 ∨ i = 3910 ∨ i = 3911 ∨ i = 3912 ∨ i = 3913 ∨ i = 3914 ∨ i = 3915 ∨ i = 3916 ∨ i = 3917 ∨ i = 3918 ∨ i = 3919 ∨ i = 3920 ∨ i = 3921 ∨ i = 3922 ∨ i = 3923 ∨ i = 3924 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_3900, cov13_3901, cov13_3902, cov13_3903, cov13_3904, cov13_3905, cov13_3906, cov13_3907, cov13_3908, cov13_3909, cov13_3910, cov13_3911, cov13_3912, cov13_3913, cov13_3914, cov13_3915, cov13_3916, cov13_3917, cov13_3918, cov13_3919, cov13_3920, cov13_3921, cov13_3922, cov13_3923, cov13_3924]

end SymPlGH.Paper.Census
